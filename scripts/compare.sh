#!/usr/bin/env bash
# Run the installed Lean kernel and the verified con-ron checker.
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $# -le 1 ]] || { echo 'usage: scripts/compare.sh [fresh-build-directory]' >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset LEAN_PATH LEAN_SRC_PATH
root=$(pwd -P)
checker=$(command -v con-ron)
checker=$(realpath "$checker")
[[ -x "$checker" ]] || { echo 'Missing con-ron on PATH' >&2; exit 2; }
# PalomarSubmission/checker-revisions.json for leanprover/lean4:v4.36.0.
pin=ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de
[[ $(sha256sum "$checker" | cut -d' ' -f1) == "$pin" ]] || {
  echo 'Expected the Palomar con-ron from v4.37.0-rc2.' >&2; exit 2;
}
echo "con-ron sha256 $pin"
echo 'Kernels: con-ron --jobs=2 --verified and Lean default'
args=()
if [[ $# == 1 ]]; then
  work=$(realpath "$1")
  [[ $work == "$root"/.lake/verify-* && -f $work/exports.sha256 ]] || exit 2
  (cd "$work" && sha256sum --check exports.sha256)
  args+=(--challenge-from-export "$work/Challenge.ndjson" --solution-from-export "$work/Solution.ndjson")
fi
mkdir -p .lake/audit
temp=$(mktemp -d "$root/.lake/audit/comparator.XXXXXXXX")
config="$temp/config.json"
trap 'rm -f -- "$config"; rmdir "$temp" 2>/dev/null || true' EXIT

python3 -B - "$config" "$checker" <<'PY'
import json
from pathlib import Path
import sys

cfg = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
expected = dict(challenge_module="Challenge", solution_module="Solution",
                theorem_names=["Exciton.bilayer_phases","Exciton.canonical_response","Exciton.plane_bounds","Exciton.fixed_distance","Exciton.no_flat_bands","Exciton.all_temperatures","Exciton.insulating_ground","Exciton.plateau_energies","Exciton.ground_multiplet","Exciton.interior_charge"],
                permitted_axioms=["propext", "Classical.choice", "Quot.sound"])
if cfg != expected:
    raise SystemExit("Unexpected submitted configuration")
cfg["external_kernels"] = {"con-ron": [sys.argv[2], "--jobs=2", "--verified"]}
with open(sys.argv[1], "x", encoding="utf-8") as f:
    json.dump(cfg, f, indent=2)
PY

nice -n 10 lake comparator --config "$config" "${args[@]}"
