#!/usr/bin/env python3
"""Build and audit the proof once, or verify the research input manifest offline."""

from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ.get("JOBS", "4"))
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
GOALS = [
    ("Exciton.bilayer_phases", "BilayerPhases", Path("Solution.lean")),
    ("Exciton.canonical_response", "CanonicalResponse", Path("Solution.lean")),
    ("Exciton.plane_bounds", "PlaneBounds", Path("Solution.lean")),
    ("Exciton.fixed_distance", "LocalFloor", Path("Solution.lean")),
    ("Exciton.no_flat_bands", "TwoBandSigns", Path("Solution.lean")),
    ("Exciton.all_temperatures", "AllTemperatures", Path("Solution.lean")),
    ("Exciton.insulating_ground", "InsulatingGround", Path("Solution.lean")),
    ("Exciton.plateau_energies", "PlateauEnergies", Path("Solution.lean")),
    ("Exciton.ground_multiplet", "GroundMultiplet", Path("Solution.lean")),
    ("Exciton.interior_charge", "InteriorChargeGap", Path("Solution.lean")),
]
TARGETS = [name for name, _, _ in GOALS]
STATEMENTS = [f"theorem {name.split('.')[1]} : {prop} := by sorry" for name, prop, _ in GOALS]
BAN = re.compile(r"\b(sorry|admit|axiom|axioms|native_decide|implemented_by|extern|sorryAx|"
                 r"ofReduceBool|ofReduceNat|unsafe|run_tac|run_cmd|elab|macro|opaque|partial|"
                 r"set_heartbeats|compiler_ignore|trustCompiler|debug_skipKernelTC)\b")


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(file):
    return Path(file).read_text(encoding="utf-8")


def imports(code):
    return re.findall(r"^(?:public )?import (\S+)", code, re.M)


def load_json(path):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            require(key not in out, f"Duplicate key in {path}: {key}")
            out[key] = value
        return out
    return json.loads(read(path), object_pairs_hook=unique)


def check_metadata(cfg):
    """Check the Palomar person records and release metadata without a YAML dependency."""
    meta = load_json("formalization.yaml")
    project = meta["project"]
    person = {"name": "Kou Misaki", "github": "takkyu2", "orcid": "0009-0002-7439-7066"}
    require(meta["version"] == "v0.4" and project["license"] == "Apache-2.0"
            and project["authors"] == [person]
            and project["responsible_maintainers"] == [person]
            and 0 < len(project["name"]) <= 300
            and 0 < len(project["description"]) <= 10000, "Unexpected project metadata")
    require(meta["alignment"] == {"targets": cfg["theorem_names"]}, "Comparator target mismatch")
    methods = meta["automation"]["methods"]
    require(len(methods) == 1 and methods[0].get("method") == "agent"
            and methods[0].get("framework") == "OpenAI Codex",
            "Unexpected automation metadata")
    proof, *references = meta["sources"]
    require(proof["title"] == project["name"] and proof["authors"] == project["authors"]
            and proof["type"] == "original-proof" and proof["relationship"] == "other",
            "Unexpected proof provenance")
    require(all(
        ref["relationship"] == "background" and ref["type"] == "paper"
        and ref["authors"] and all(isinstance(a, dict) and a.get("name") for a in ref["authors"])
        for ref in references), "Invalid background references")
    related = meta.get("related_formalizations", [])
    require(all(
        isinstance(r, dict) and isinstance(r.get("id"), str) and r["id"].startswith("https://")
        and isinstance(r.get("relationship"), str) and r["relationship"].strip()
        for r in related), "Invalid related_formalizations metadata")
    require(meta["review"]["status"] == "self-assessed", "Unexpected review status")
    status = meta["status"]
    require(status["sorry_count"] == status["sorry_in_definitions"] == 0 and status["axioms"] == AX,
            "Proof metadata mismatch")
    results = status["main_results"]
    require(len(results) == len(GOALS), "Wrong number of main results")
    for result, (name, _, path) in zip(results, GOALS):
        require(result["declaration"] == name and result["file"] == str(path)
                and result["comparator_config"] == "comparator.json"
                and result["sorry_count"] == 0 and result["axioms"] == AX
                and result["literature_dependencies"] == [], f"Result metadata mismatch for {name}")
    cff = read("CITATION.cff")
    require(f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
            and 'repository-code: "https://github.com/takkyu2/exciton-bilayer-lean"' in cff
            and "license: Apache-2.0" in cff
            and f'https://orcid.org/{person["orcid"]}' in cff, "Citation metadata mismatch")


def release_files():
    for folder, subdirs, filenames in os.walk("."):
        subdirs[:] = sorted(d for d in subdirs if d not in (".lake", ".git", ".dev", "__pycache__"))
        for d in subdirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(filenames):
            if name in (".git", ".DS_Store"):
                continue
            path = Path(folder, name)
            require(path.is_file() and not path.is_symlink(), f"Unexpected file type at {path}")
            yield path


def audit():
    require(JOBS == 4, "Invalid number of workers")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    require(version.startswith("Lean (version 4.36.0,"), version)
    print(version, flush=True)
    require("commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, "Unexpected Lean revision")
    require(hashlib.sha256(Path("lakefile.toml").read_bytes()).hexdigest() ==
            "b74a211ee46c33da07e921a61aa4c19955a1e034bd1f683d68b3fade8087956b",
            "Unexpected build settings")
    require(hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest() ==
            "9ee23741551fdcbdbfc71ef2639d6ee6efd81ee8190bde60d41331d61dc4a831",
            "Unexpected package manifest")
    deps = load_json("lake-manifest.json")["packages"]
    require([(p["inputRev"], p["rev"]) for p in deps if p["name"] == "mathlib"] ==
            [("v4.36.0", REV)], "Unexpected Mathlib revision")
    for dep in deps:
        root = Path(".lake/packages", dep["name"])
        actual = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "rev-parse", "HEAD"], text=True)
        require(actual.strip() == dep["rev"], f"Wrong revision in {root}")
        subprocess.run(["git", "--no-optional-locks", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
        extra = subprocess.check_output(["git", "--no-optional-locks", "-C", root, "ls-files", "--others",
                                         "--exclude-standard", "--", "*.lean"])
        require(not extra, f"Untracked Lean sources in {root}")
    checker = shutil.which("con-ron")
    require(checker and hashlib.sha256(Path(checker).read_bytes()).hexdigest() ==
            "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de",
            "Use the Palomar con-ron for Lean 4.36.0 on PATH")
    require(shutil.which("bwrap"), "Missing bubblewrap")
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    spec = read("Challenge.lean")
    require(len(spec.splitlines()) <= 1000 and Path("Challenge.lean").stat().st_size <= 102400,
            "Challenge too large")
    require(spec.startswith("module\n\npublic import Mathlib\n\n") and imports(spec) == ["Mathlib"],
            "Unexpected challenge imports")
    # Compare the independent source declarations, including every bound and quantifier.
    # The kernel-level comparison in Interface.lean also checks the resolved constants.
    model = "\n".join(read(p) for p in sorted(Path("Exciton").glob("*.lean")))
    clauses = re.findall(r"^(?:def|abbrev|inductive|structure|instance) [^\n]*(?:\n[ \t][^\n]*)*", spec, re.M)
    require(clauses, "Empty independent model")
    for clause in clauses:
        require("\n"+clause+"\n" in model, "Independent clause differs from solution: "+clause.splitlines()[0])
    require(re.findall(r"^theorem .*", spec, re.M) == STATEMENTS and spec.count("sorry") == len(GOALS),
            "Only the independent statements may contain placeholders")
    solution = read("Solution.lean")
    inventory = ["Exciton." + t for t in re.findall(r"^theorem\s+(\w+)", solution, re.M)]
    for (name, prop, path), statement in zip(GOALS, STATEMENTS):
        require(read(path).count(statement.removesuffix(" by sorry")) == 1,
                f"Missing unconditional proof of {name} : {prop}")
    require(inventory == TARGETS, "Invalid solution inventory")
    require(re.findall(r"^#print axioms (\S+)$", read("Axioms.lean"), re.M) == inventory,
            "Update Axioms.lean")
    nodes = [Path("Challenge.lean"), Path("Solution.lean"), *sorted(Path("Exciton").rglob("*.lean"))]
    files = [*nodes, Path("Axioms.lean"), Path("scripts/Interface.lean")]
    actual = set()
    total = 0
    sizes = {"comparator.json": 2**20, "lakefile.toml": 2**20, "lakefile.lean": 2**20,
             "LICENSE": 2**20, "formalization.yaml": 256 * 1024}
    require(Path("lakefile.toml").is_file() and not Path("lakefile.lean").exists(),
            "Expected only lakefile.toml")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    for path in release_files():
        size = path.stat().st_size
        if path.name in sizes or path.name.startswith("lakefile."):
            require(size <= sizes.get(path.name, 2**20), f"Oversized {path}")
        total += size
        if path.suffix == ".lean":
            actual.add(path)
    print(f"Project size {total} bytes, {len(actual)} Lean files.", flush=True)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    require(actual == set(files), "Unexpected or missing Lean source")
    graph = {}
    for p in files:
        code = read(p)
        require(not p.is_symlink() and code.startswith("module\n") and len(code.splitlines()) <= 10000,
                f"Module header, symlink or line limit: {p}")
        scan = re.sub(r"^#print axioms ", "", code, flags=re.M) if p == Path("Axioms.lean") else code
        if p == Path("Challenge.lean"):
            for statement in STATEMENTS:
                scan = scan.replace(statement, "", 1)
        match = BAN.search(re.sub(r"^/-! [^/\n]* -/$", "", scan, flags=re.M))
        require(not match, f"Prohibited token in {p}: {match and match[0]}")
        if p not in nodes:
            continue
        deps = imports(code)
        require(all(n == "Mathlib" or n.startswith(("Mathlib.", "Exciton.")) for n in deps),
                f"Forbidden import in {p}")
        graph[p] = {Path(n.replace(".", "/") + ".lean") for n in deps if n.startswith("Exciton.")}
    visited = {Path("Challenge.lean")}
    stack = [Path("Solution.lean")]
    while stack:
        path = stack.pop()
        require(path in graph, f"Missing module {path}")
        if path not in visited:
            visited.add(path)
            stack.extend(graph[path])
    require(visited == set(graph), "Unreachable proof module")
    return graph, inventory, files


SUPPORT = tuple(map(Path, (
    ".github/workflows/palomar-preflight.yml", "CITATION.cff",
    "lean-toolchain", "lake-manifest.json", "lakefile.toml", "comparator.json",
    "LICENSE", "scripts/verify.sh", "scripts/check.py", "scripts/compare.sh", "formalization.yaml")))


def manifest(paths):
    """Hash the raw bytes of the verification inputs in path order."""
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n"
                   for p in sorted(paths, key=lambda p: p.as_posix()))


def fingerprint(files):
    return manifest([*files, *SUPPORT])


def digest(rows):
    return hashlib.sha256(rows.encode("utf-8")).hexdigest()


def check_manifest():
    """Check the recorded inputs and static contract offline without invoking Lean."""
    cfg = load_json("comparator.json")
    require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "Unexpected comparator config")
    require("external_kernels" not in cfg, "comparator.json must omit external_kernels")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    require(hashlib.sha256(Path("LICENSE").read_bytes()).hexdigest() ==
            "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
            "Unexpected Apache-2.0 text")
    check_metadata(cfg)
    files = set(release_files())
    total = sum(p.stat().st_size for p in files)
    require(total <= 500 * 2**20, "Project exceeds repository limit")
    lean = {p for p in files if p.suffix == ".lean"}
    require(set(SUPPORT) <= files, "Unexpected or missing verification inputs")
    extra = files - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), "Unexpected files outside docs")
    rows = fingerprint(lean)
    require(rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from the recorded manifest")
    print(f"Project: {len(files)} files, {total} bytes")
    print(f"Lean files: {len(lean)}. Verification inputs: {len(rows.splitlines())}.")
    print(f"lean-sha256        {digest(manifest(lean))}")
    print(f"inputs-sha256      {digest(rows)}")


def run(logs, job):
    label, args = job
    dest = logs / (label + ".log")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as output:
        p = subprocess.run(["lean", "-j1", "-DautoImplicit=false", "-Dpp.unicode.fun=true", *args],
                           stdout=output, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    return label, p.returncode, dest


def report(result):
    label, status, path = result
    output = read(path)
    print(output, end="", flush=True)
    if label == "Challenge.lean":
        lines = read(label).splitlines()
        expected = [f"{label}:{lines.index(s) + 1}:8: warning: declaration uses `sorry`"
                    for s in STATEMENTS]
        require(status == 0 and output.splitlines() == expected, "Unexpected statement diagnostics")
    else:
        require(status == 0 and "warning:" not in output, f"{label} failed or warned (status {status})")
    return output


def batch(pool, logs, jobs):
    tasks = [pool.submit(run, logs, job) for job in jobs]
    return {job[0]: report(task.result()) for job, task in zip(jobs, tasks)}


def schedule(pool, logs, lib, graph):
    """Keep the longest chains moving. Check logs in a fixed topological order."""
    children = {p: [] for p in graph}
    remaining = {p: len(deps) for p, deps in graph.items()}
    for p, deps in graph.items():
        for d in deps:
            children[d].append(p)
    order = []
    pending = set(graph)
    while pending:
        ready = sorted(p for p in pending if not graph[p].intersection(pending))
        require(ready, "Cycle in project imports")
        order.extend(ready)
        pending.difference_update(ready)
    depth = {}
    for p in reversed(order):
        depth[p] = 1 + max((depth[c] for c in children[p]), default=0)
    print(f"Building {len(order)} modules, longest chain {max(depth.values())}.", flush=True)
    queue = [(-depth[p], p) for p in order if remaining[p] == 0]
    heapq.heapify(queue)
    running = {}
    results = {}
    index = 0
    while running or queue:
        while queue and len(running) < JOBS:
            _, p = heapq.heappop(queue)
            obj = (lib / p).with_suffix(".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            job = (str(p), ["-o", str(obj), str(p)])
            running[pool.submit(run, logs, job)] = p
        finished, _ = wait(running, return_when=FIRST_COMPLETED)
        for task in sorted(finished, key=running.get):
            p = running.pop(task)
            results[p] = task.result()
            if results[p][1] != 0:
                report(results[p])
            for c in children[p]:
                remaining[c] -= 1
                if remaining[c] == 0:
                    heapq.heappush(queue, (-depth[c], c))
        while index < len(order) and order[index] in results:
            p = order[index]
            report(results.pop(p))
            index += 1
            print(f"[{index}/{len(order)}] Built {p}", flush=True)
    require(index == len(order), "Incomplete clean build")


def check_axioms(output, expected):
    found = []
    for line in re.sub(r",\n[ \t]+", ", ", output).splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]+)\]", line)
        require(m and sorted("Classical.choice" if a == "choice" else a
                             for a in m[2].split(", ")) == sorted(AX),
                "Unexpected axiom report: " + line)
        found.append(m[1])
    require(found == expected, "Axiom order or coverage mismatch")


# Lake/CLI/Check.lean, compareIt and primitiveTargets in the pinned Lean release.
# The two verified exports are made here directly from this run's private output tree.
PRIMITIVES = [
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div",
    "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor",
    "Nat.shiftLeft", "Nat.shiftRight", "String.ofList", "Char.ofNat",
    "List", "eagerReduce", "Nat", "String", "String.mk", "Char",
    "optParam", "autoParam", "semiOutParam", "outParam",
]


def file_hash(path):
    hasher = hashlib.sha256()
    with path.open("rb") as src:
        for data in iter(lambda: src.read(1024 * 1024), b""):
            hasher.update(data)
    return hasher.hexdigest()


def compare(work, inventory):
    logs = work / "logs"
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    exporter = prefix / "bin" / "leanexport"
    print("leanexport sha256", file_hash(exporter), flush=True)
    print("leanchecker sha256", file_hash(prefix / "bin" / "leanchecker"), flush=True)
    targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *inventory, *AX, *PRIMITIVES]
    rows = []
    for name in ("Challenge", "Solution"):
        dest = work / (name + ".ndjson")
        err = logs / ("export-" + name + ".log")
        print(f"Exporting {name} from the fresh build.", flush=True)
        with dest.open("xb") as out, err.open("xb") as log:
            proc = subprocess.run([str(exporter), name, "--", *targets], stdin=subprocess.DEVNULL,
                                  stdout=out, stderr=log)
        if proc.returncode:
            raise SystemExit(f"{name} export failed: {read(err)}")
        with dest.open("rb") as src:
            version = json.loads(src.readline())["meta"]["lean"]
        require(version["version"] == "4.36.0" and
                version["githash"] == "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9",
                f"Unexpected export version for {name}")
        row = f"{file_hash(dest)}  {dest.name}\n"
        rows.append(row)
        print(f"{dest.stat().st_size} bytes. {row}", end="", flush=True)
    (work / "exports.sha256").write_text("".join(rows), encoding="utf-8")
    print("Checking both exports with lake comparator.", flush=True)
    dest = logs / "comparator.log"
    with dest.open("xb") as out:
        proc = subprocess.run(["scripts/compare.sh", str(work)], stdout=out,
                              stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
    output = read(dest)
    print(output, end="", flush=True)
    require(proc.returncode == 0 and "con-ron kernel accepts the solution" in output
            and "Lean default kernel accepts the solution" in output
            and "Your solution is okay!" in output, "Kernel comparison failed")
    for name, row in zip(("Challenge", "Solution"), rows):
        require(file_hash(work / (name + ".ndjson")) == row.split()[0],
                f"{name} export changed during checking")


def build(work, graph, inventory):
    lib = work / "lib"
    lib.mkdir()
    logs = work / "logs"
    logs.mkdir()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    roots = [p for p in lean_path.split(os.pathsep)
             if p and Path(p).resolve() != ROOT / ".lake/build/lib/lean"]
    for root in roots:
        for item in ("Exciton", "Solution.olean", "Challenge.olean"):
            require(not (Path(root) / item).exists(), f"Unexpected project artifacts in {root}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib.resolve()), *roots])
    print(f"One build pass, at most {JOBS} workers, one Lean thread each", flush=True)
    with ThreadPoolExecutor(max_workers=JOBS) as pool:
        schedule(pool, logs, lib, graph)
        output = batch(pool, logs, [("axioms", ["Axioms.lean"])])
        check_axioms(output["axioms"], inventory)
        print(f"Checked axiom reports for {len(inventory)} public theorems.", flush=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
        ext = "dylib" if sys.platform == "darwin" else "so"
        lake = prefix / "lib" / "lean" / f"libLake_shared.{ext}"
        modules = work / "modules.txt"
        modules.write_text("".join(".".join(p.with_suffix("").parts) + "\n"
                                   for p in sorted(graph) if p != Path("Challenge.lean")), encoding="utf-8")
        driver = Path("scripts/Interface.lean")
        batch(pool, logs, [("interface", [f"--load-dynlib={lake}", "--run",
                                         str(driver), "comparator.json", str(modules)])])


if __name__ == "__main__":
    if sys.argv[1:] == ["--manifest"]:
        check_manifest()
        raise SystemExit(0)
    require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest]")
    start = time.monotonic()
    graph, inventory, files = audit()
    inputs = fingerprint(files)
    print(f"Lean files: {len(files)}. Verification inputs: {len(inputs.splitlines())}.", flush=True)
    print(f"lean-sha256        {digest(manifest(files))}", flush=True)
    print(f"inputs-sha256      {digest(inputs)}", flush=True)
    work = Path(tempfile.mkdtemp(prefix="verify-", dir=".lake"))
    print("Build directory:", work, flush=True)
    (work / "sources.sha256").write_text(inputs, encoding="utf-8")
    build(work, graph, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during build")
    print(f"Lean build and interface audit passed in {time.monotonic() - start:.1f} seconds.", flush=True)
    compare(work, inventory)
    require(fingerprint(files) == inputs, "Verification inputs changed during comparison")
    print(f"All Lean and comparator checks passed in {time.monotonic() - start:.1f} seconds.", flush=True)
