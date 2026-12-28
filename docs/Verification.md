# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verify log](verification/verify.log) ·
[Resource log](verification/resources.log) ·
[Format log](verification/format.log) ·
[Export hashes](verification/exports.sha256) ·
[Input manifest](verification/sources.sha256)

This document records the complete Linux x86-64 verification executed on
28 December 2026 UTC (`12:02:35` UTC) together with the post-packaging offline
integrity checks on this standalone repository.

## Summary of the Linux timed verification run

A single fresh build, full local declaration audit, export generation, and
dual-kernel Lake Comparator replay ([`scripts/verify.sh`](../scripts/verify.sh),
`VERIFY_JOBS=4`, one thread per Lean worker) compiled all **2,318** buildable
modules (`Challenge.lean`, `Solution.lean`, and all 2,316 `Exciton/` modules,
longest dependency chain `562`) into an empty `.lake/verify-*` output tree with
zero warnings in the solution closure, verified all ten public axiom reports via
[`Axioms.lean`](../Axioms.lean), audited all **21,771** local solution kernel
declarations and **209** challenge model declarations via
[`scripts/Interface.lean`](../scripts/Interface.lean), exported `Challenge.ndjson`
and `Solution.ndjson` with pinned `leanexport`, and verified both exports inside
`bubblewrap` via [`scripts/compare.sh`](../scripts/compare.sh).

| Check | Measured result |
| --- | --- |
| Clean build (`VERIFY_JOBS=4`, 2,318 modules) | Exit code `0`; zero warnings or errors in `Solution` and all 2,316 `Exciton/` modules ([`verify.log#L19`](verification/verify.log#L19)) |
| Public axiom audit (`Axioms.lean`) | All 10 targets depend solely on `propext`, `Classical.choice`, `Quot.sound` ([`verify.log#L2337`](verification/verify.log#L2337)) |
| Local interface and declaration audit (`Interface.lean`) | Audited 2,317 solution modules and all **21,771** local kernel declarations (16,962 theorems, 4,039 definitions, 17 recursive helpers, 2 inductive helpers disjoint from logical dependencies) plus **209** challenge model declarations (48 theorems, 141 definitions); exact type and model match for all 10 targets ([`verify.log#L2350`](verification/verify.log#L2350)) |
| `con-ron --jobs=2 --verified` | Accepted **91,050** exported declarations on the first pass in `27.03 s` (peak RSS `838,948` KiB) ([`verify.log#L2380`](verification/verify.log#L2380)) |
| Lean 4.36.0 default kernel (`leanchecker`) | Accepted identical `Solution.ndjson` export in `207.25 s` (peak RSS `1,579,212` KiB), ending with `Your solution is okay!` ([`verify.log#L2383`](verification/verify.log#L2383)) |
| End-to-end wall time and peak memory | Build + interface audit `1,465.3 s`; total end-to-end `1,775.1 s` (`4,590.34 s` user, `1,181.97 s` system); process-tree sampled peak summed RSS `16,020,052` KiB (`15.28` GiB); max single child RSS `8,015,220` KiB (`7.64` GiB) ([`resources.log`](verification/resources.log)) |

[`docs/verification/measure.py`](verification/measure.py) sampled the launched
verification process and its descendants at 1-second intervals; summed RSS counts
shared memory pages once per concurrent worker process. Export sizes were
`202,807,912` bytes for `Challenge.ndjson` (`8.01 s`, peak RSS `6,747,780` KiB) and
`978,393,644` bytes for `Solution.ndjson` (`36.02 s`, peak RSS `8,015,392` KiB),
and both SHA-256 digests were rechecked after dual-kernel comparison.

## Standalone packaging updates after the timed run

Standalone packaging for public release and Palomar readiness kept **100% of all
2,320 Lean source files byte-for-byte identical** to the VM-verified build:

* **Zero changes to any `.lean` file.** Every file in `Exciton/` (2,316 files),
  `Challenge.lean`, `Solution.lean`, `Axioms.lean`, and `scripts/Interface.lean`
  is byte-for-byte identical to the Linux VM run, preserving the exact
  `lean-sha256` digest
  `df9ba9ddecb01d60f6806dabb3e5300d9ad92fe5cd0c6ad8fdae54028f65df9d` logged in
  [`verify.log`](verification/verify.log).
* **Zero changes to build and kernel-replay scripts.** `lean-toolchain`,
  `lakefile.toml`, `lake-manifest.json`, `comparator.json`, `LICENSE`,
  `scripts/verify.sh`, and `scripts/compare.sh` are byte-for-byte identical to
  the Linux VM run.
* **Release metadata and English documentation.** Upgraded
  [`formalization.yaml`](../formalization.yaml) to complete v0.4 provenance
  (adding background literature records, `related_formalizations`, and full
  `fidelity.divergences`), added [`CITATION.cff`](../CITATION.cff) and
  [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
  extended `SUPPORT` and metadata checks in [`scripts/check.py`](../scripts/check.py),
  removed internal Japanese development notes, replaced the
  documentation with the English suite (`README.md`, `docs/Proof.md`,
  `docs/Modules.md`, `docs/Verification.md`), and updated
  [`docs/verification/sources.sha256`](verification/sources.sha256) to cover all
  2,331 standalone verification inputs.

## Palomar format checks

[`docs/verification/format.log`](verification/format.log) records the read-only
`PalomarSubmission` format validation run via
[`docs/verification/palomar.py`](verification/palomar.py) against
`submission_contract.py`, `source_requirements.py`, and `verify_submission.py`:

* All **2,320** `.lean` files start with `module` and obey the `10,000`-line per-file
  cap (`182,608` total physical lines; `181,927` lines in `Solution.lean` and
  `Exciton/`).
* [`Challenge.lean`](../Challenge.lean) is the longest file at **509 physical lines**
  and **23,857 bytes** (well below Palomar's 1,000-line / 100 KiB hard cap) and
  imports only pinned `Mathlib`.
* All 10 theorem targets, 3 standard axioms, 26 kernel primitive targets, and 43
  ordered export targets match `comparator.json` and `formalization.yaml`, with
  `external_kernels` omitted from `comparator.json`.

## Pinned environment and cryptographic fingerprints

| Item | Verified value |
| --- | --- |
| Linux verification host | x86-64 Linux (`gcp-feynman-c4d`), `bubblewrap` |
| Lean toolchain | `leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `leanexport` SHA-256 | `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5` |
| `leanchecker` SHA-256 | `2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798` |
| Palomar `con-ron` (`v4.37.0-rc2`) SHA-256 | `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| Apache-2.0 [`LICENSE`](../LICENSE) SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` |
| `lean-sha256` (all 2,320 `.lean` files, **invariant**) | `df9ba9ddecb01d60f6806dabb3e5300d9ad92fe5cd0c6ad8fdae54028f65df9d` |
| `inputs-sha256` (standalone tree, 2,331 inputs) | `e9e63d5bca870202d577ecca50ecab346b9e437898053d41d8a0e67493fd3386` |
| `inputs-sha256` (pre-packaging Linux VM run, 2,329 inputs) | `3a7b536395025e692376856b8eb70d628693f4c18f69e7a17bd8af007d080e08` |
| `Challenge.ndjson` export SHA-256 (timed run) | `fbe2f1e7a850506be839abbbcb05a116cdef22b683331d5a11781ec57c4ae622` |
| `Solution.ndjson` export SHA-256 (timed run) | `31b2842171190817bdec7d5de2cf8a84e80e8d10b947e96d4ee36ace6eb72ee9` |

## Reproducing the verification

To check all 2,331 recorded input digests, metadata, and static contract offline
without invoking Lean:

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

To reproduce the complete clean single-pass build, 21,771-declaration audit, and
dual-kernel Lake Comparator replay on an x86-64 Linux host with Lean 4.36.0
(`elan`), pinned Mathlib cache, `bubblewrap`, and Palomar's `con-ron` installed:

```bash
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
lake exe cache get
VERIFY_JOBS=4 scripts/verify.sh
```

To record process-tree wall time and RSS alongside the same single verification
pass, replace the final line with `VERIFY_JOBS=4 python3 -B docs/verification/measure.py`.
`scripts/verify.sh` invokes `scripts/compare.sh` automatically on the fresh exports,
so no second run is required. These checks constitute a local self-assessment rather
than independent peer review or hosted Palomar Registry certification.
