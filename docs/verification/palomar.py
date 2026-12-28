#!/usr/bin/env python3
"""Run only the local, read-only Palomar format checks from the project root."""

import hashlib
from pathlib import Path
import runpy
import subprocess
import sys

trusted = Path("/opt/palomar/PalomarSubmission")
sys.path.insert(0, str(trusted))
from scripts import source_requirements, submission_contract, verify_submission

checker = runpy.run_path("scripts/check.py")
prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version)
for mod in (submission_contract, source_requirements, verify_submission):
    p = Path(mod.__file__)
    print("SHA256", hashlib.sha256(p.read_bytes()).hexdigest(), p.name)

info = submission_contract.load_formalization_metadata(Path("formalization.yaml"))
config = verify_submission.load_comparator_config(Path("comparator.json"))
assert info["alignment"]["targets"] == config["theorem_names"] == checker["TARGETS"]
print("Metadata and comparator configuration agree on", len(config["theorem_names"]), "theorems.")
primitives = verify_submission.primitive_targets(prefix)
targets = verify_submission.comparator_export_targets(config, primitives)
assert targets == ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *checker["TARGETS"],
                   *checker["AX"], *checker["PRIMITIVES"]]
print(len(primitives), "kernel primitive targets and", len(targets), "ordered export targets agree.")

paths = [p for p in checker["release_files"]() if p.suffix == ".lean"]
counts = []
for p in paths:
    contents = p.read_bytes().decode("utf-8")
    issues = source_requirements.source_issues(contents, p.as_posix())
    if issues:
        sys.exit(str(issues))
    counts.append((source_requirements.physical_lines(contents), p.as_posix()))
maximum, name = max(counts)
print(len(paths), "Lean source headers and line counts passed.")
print("All", sum(n for n, path in counts), "physical lines. Maximum", maximum, "in", name)
print("Solution and dependencies", sum(n for n, path in counts
      if path.startswith("Exciton/") or path == "Solution.lean"), "physical lines.")
print("No registry request or kernel run in this format check.")
