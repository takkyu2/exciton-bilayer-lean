#!/usr/bin/env python3
"""Time one VM verification and sample only its own process tree on Linux."""

import os
from pathlib import Path
import resource
import subprocess
import sys
import time


def sample(root):
    todo = [root]
    observed = {}
    while todo:
        pid = todo.pop()
        if pid in observed:
            continue
        base = Path("/proc") / str(pid)
        try:
            for childlist in (base / "task").glob("*/children"):
                try:
                    todo.extend(map(int, childlist.read_text().split()))
                except OSError:
                    pass
            name = (base / "comm").read_text().strip()
            rss = next((int(line.split()[1]) for line in (base / "status").read_text().splitlines()
                        if line.startswith("VmRSS:")), 0)
            observed[pid] = name, rss
        except OSError:
            pass
    return observed


def main():
    os.chdir(Path(__file__).resolve().parents[2])
    if sys.platform != "linux" or os.environ.get("VERIFY_JOBS") != "4":
        sys.exit("Run on the dedicated Linux VM with VERIFY_JOBS=4.")
    path = Path(".dev") / time.strftime("verification-%Y%m%dT%H%M%SZ", time.gmtime())
    path.mkdir()
    print(path, flush=True)
    (path / "monitor.pid").write_text(str(os.getpid()) + "\n")
    started = time.monotonic()
    with (path / "resources.log").open("x", buffering=1) as report, \
            (path / "verify.log").open("xb") as output:
        def elapsed():
            return time.monotonic() - started

        def record(line):
            print(f"{elapsed():9.2f} s  {line}", file=report)

        record("Start UTC " + time.strftime("%Y-%m-%d %H:%M:%S", time.gmtime()))
        record("VERIFY_JOBS=4 scripts/verify.sh")
        record("RSS in KiB. The tree sum counts shared pages more than once. Sample interval 1 s.")
        proc = subprocess.Popen(["scripts/verify.sh"], stdin=subprocess.DEVNULL,
                                stdout=output, stderr=subprocess.STDOUT)
        peak = 0
        active = {}
        while proc.poll() is None:
            seen = sample(proc.pid)
            rss = sum(mem for name, mem in seen.values())
            peak = max(peak, rss)
            for pid, (name, mem) in seen.items():
                if name in {"leanexport", "lake", "con-ron", "leanchecker"}:
                    if pid not in active:
                        record(f"Start {name} pid={pid}")
                        active[pid] = (name, elapsed(), 0)
                    _, begin, top = active[pid]
                    active[pid] = (name, begin, max(top, mem))
            for pid in list(active):
                if pid not in seen:
                    name, begin, top = active.pop(pid)
                    record(f"End {name} pid={pid} seconds={elapsed()-begin:.2f} peak_RSS_KiB={top}")
            try:
                proc.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
        for pid, (name, begin, top) in active.items():
            record(f"End {name} pid={pid} seconds={elapsed()-begin:.2f} peak_RSS_KiB={top}")
        usage = resource.getrusage(resource.RUSAGE_CHILDREN)
        record(f"Process tree peak sampled sum_RSS_KiB={peak}")
        record(f"Child maxrss_KiB={usage.ru_maxrss}")
        record(f"Child CPU user={usage.ru_utime:.2f} s system={usage.ru_stime:.2f} s")
        record(f"Exit status {proc.returncode}")
    (path / "status").write_text(str(proc.returncode) + "\n")
    return proc.returncode


if __name__ == "__main__":
    sys.exit(main())
