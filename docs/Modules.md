# Module Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

This repository contains **2,320** Lean 4.36.0 `module` source files totaling
**182,608** physical lines. Every file in `Exciton/` is reachable from
[`Solution.lean`](../Solution.lean) (zero unused proof modules).

## Top-level entry points and verification harness

| File | Physical lines | Role |
| --- | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 509 | Self-contained independent specification importing only `Mathlib`, defining the microscopic model and stating all ten public theorems with one deliberate `sorry` placeholder each (23,857 bytes). |
| [`Solution.lean`](../Solution.lean) | 38 | Public proof entry point assembling all ten theorems from `Exciton/` without importing `Challenge.lean`, plus five additional checked estimate modules (`AllSparse`, `AvensDensity`, `ExchangeContrast`, `MedialOrder`, `ReserveReach`). |
| [`Axioms.lean`](../Axioms.lean) | 14 | Prints the kernel axiom dependencies for all ten public targets in `Solution.lean`. |
| [`scripts/Interface.lean`](../scripts/Interface.lean) | 158 | Independent preflight diagnostic loading `Challenge` and `Solution` into separate environments, auditing all 21,771 local solution kernel declarations and 209 challenge model declarations, and running `Lake.Check.compareAt` and `Lake.Check.checkAxioms`. |

## Disjoint thematic map of `Exciton/` (2,316 modules, 181,889 lines)

Every module in `Exciton/` is assigned to exactly one of the eight thematic layers below
by its primary Lean namespace, partitioning all 2,316 files cleanly with zero overlap.

| Stage | Primary namespaces | Files | Physical lines | Flagship modules and mathematical role |
| --- | --- | ---: | ---: | --- |
| 1. Microscopic bilayer, canonical positivity, and planar upper bounds | `Exciton`, `Plane`, `Torus`, `Mirror`, `Spread`, `SoftTwist` | 132 | 10,877 | [`Model`](../Exciton/Model.lean), [`CAR`](../Exciton/CAR.lean), [`Sector`](../Exciton/Sector.lean), [`Duality`](../Exciton/Duality.lean), [`Positivity`](../Exciton/Positivity.lean), [`Gauge`](../Exciton/Gauge.lean), [`Plane`](../Exciton/Plane.lean), [`Power`](../Exciton/Power.lean), [`Chart`](../Exciton/Chart.lean), [`Occupation`](../Exciton/Occupation.lean), [`Planar`](../Exciton/Planar.lean), [`MoveEnd`](../Exciton/MoveEnd.lean), [`DistanceFloor`](../Exciton/DistanceFloor.lean), [`Bloch`](../Exciton/Bloch.lean), [`MirrorResponse`](../Exciton/MirrorResponse.lean), [`BeaconModes`](../Exciton/BeaconModes.lean), [`BeaconPeak`](../Exciton/BeaconPeak.lean), [`BeaconSum`](../Exciton/BeaconSum.lean), [`BeaconLaws`](../Exciton/BeaconLaws.lean), [`BeaconMatch`](../Exciton/BeaconMatch.lean), [`BeaconModel`](../Exciton/BeaconModel.lean), [`PublicBounds`](../Exciton/PublicBounds.lean), [`PublicPlateau`](../Exciton/PublicPlateau.lean), [`PublicMagnet`](../Exciton/PublicMagnet.lean). |
| 2. All-temperature insulator, zero-temperature isolation, and charge-plateau gaps | `Weak`, `Orbital`, `Cold`, `Expansion`, `Fragments`, `Bath`, `Board`, `Flint` | 165 | 14,212 | Weak-bond cluster expansion, dimer-orbital rotation, complex-trace canonical projection, all-temperature clustering and stiffness decay ([`Insulator`](../Exciton/Insulator.lean), [`Decay`](../Exciton/Decay.lean)), canonical ground-state spectral isolation and cooling limits ([`Padlock`](../Exciton/Padlock.lean), [`GroundResponse`](../Exciton/GroundResponse.lean)), and multi-sector charge gaps ([`SingleCharge`](../Exciton/SingleCharge.lean), [`TwoSlopes`](../Exciton/TwoSlopes.lean)). |
| 3. Bipartite ground multiplets and local pseudospin trees | `Magnet`, `Fermi`, `Grove`, `Medial`, `Atom` | 164 | 12,345 | Connected bipartite ground-state energy window and extensive staggered correlation sum ([`SpinRange`](../Exciton/SpinRange.lean), [`Subspace`](../Exciton/Subspace.lean)), subdivided fan-tree geometry and local charge-gap bounds ([`FanSize`](../Exciton/FanSize.lean), [`TreeCharge`](../Exciton/TreeCharge.lean), [`MedialOrder`](../Exciton/MedialOrder.lean)). |
| 4. Multi-island layouts, virtual superexchange, and interior charge gap | `Virtual`, `Embed`, `Circuit`, `Thermal`, `Ribbon`, `Passage`, `Cascade`, `Defect`, `Census`, `Netting`, `Kraus`, `Rotation` | 623 | 47,273 | General multi-island embeddings, uniform interior single-particle charge gap ([`ChargeFamily`](../Exciton/ChargeFamily.lean)), Schrieffer-Wolff local conjugation, second-order virtual superexchange amplitudes, multi-component circuit expansions, and defect/canonical-transfer bounds ([`ReserveReach`](../Exciton/ReserveReach.lean)). |
| 5. Coupled two-tree exchange, unit-cell tiling, and canonical reservoir | `Coupled`, `Tile`, `Desk`, `Reservoir`, `Clockwork` | 188 | 13,372 | Coupled two-tree mirror exchange, periodic island tilings, singleton-reservoir magnetization tilting, Gaussian local characteristic-function bounds, and finite Fourier number projection ([`AllSparse`](../Exciton/AllSparse.lean), [`ExchangeContrast`](../Exciton/ExchangeContrast.lean)). |
| 6. Angular representation, cosine kernels, and winding sectors | `Solis`, `Winding`, `Helix`, `EdgeLimit`, `Knots`, `Glide` | 182 | 12,010 | Real-gradient angular representation, marked cosine-kernel expansions, winding-sector decompositions, and contour-twist smoothness ([`AvensDensity`](../Exciton/AvensDensity.lean)). |
| 7. Multiscale integer vortices, Coulomb-gas bounds, and charged rings | `Glaze`, `Boreas`, `Boreas.Vortex`, `Boreas.Vortex.Drift` | 517 | 36,473 | Fröhlich-Spencer multiscale integer-vortex history bounds ($r_n = 16^n$, annular energy lower bound $1/484$), countable positive mixtures, charged-ring comparison, dyadic scale counting ([`TwinRank`](../Exciton/TwinRank.lean)), cell-level $10^{-8}$ exponent ([`JettyAverage`](../Exciton/JettyAverage.lean), [`JettyPower`](../Exciton/JettyPower.lean)), and volume-uniform freezing thresholds ([`VortChoose`](../Exciton/VortChoose.lean)). |
| 8. Ordered unit-cell assembly, 3D ODLRO, 2D algebraic bounds, and counterflow stiffness | `Atlas` | 345 | 35,327 | Concrete 2D/3D two-tree + dimer + singleton unit cell ([`GridFrame`](../Exciton/GridFrame.lean), [`GridMap`](../Exciton/GridMap.lean), [`GridPaint`](../Exciton/GridPaint.lean), [`GridRim`](../Exciton/GridRim.lean), [`GridPack`](../Exciton/GridPack.lean), [`GridDuo`](../Exciton/GridDuo.lean), [`GridForest`](../Exciton/GridForest.lean), [`TrayGeometry`](../Exciton/TrayGeometry.lean), [`TrayLevels`](../Exciton/TrayLevels.lean), [`TrayModel`](../Exciton/TrayModel.lean), [`TideWindow`](../Exciton/TideWindow.lean), [`CalmVolume`](../Exciton/CalmVolume.lean)), 3D uniform ODLRO ([`DriftAll`](../Exciton/DriftAll.lean), [`CubicScale`](../Exciton/CubicScale.lean)), 2D algebraic pair/seed/upper bounds ([`JettyAll`](../Exciton/JettyAll.lean), [`BeaconScale`](../Exciton/BeaconScale.lean), [`BeaconSeed`](../Exciton/BeaconSeed.lean), [`BeaconUpper`](../Exciton/BeaconUpper.lean)), positive counterflow stiffness ([`MeltLocal`](../Exciton/MeltLocal.lean), [`MeltWindow`](../Exciton/MeltWindow.lean)), and unified phase window ([`BeaconWindow`](../Exciton/BeaconWindow.lean)). |
| **Total `Exciton/`** | | **2,316** | **181,889** | |

## Companion scripts and verification records

| Path | Role |
| --- | --- |
| [`scripts/verify.sh`](../scripts/verify.sh) | Deterministic single-pass verification entrypoint (`VERIFY_JOBS=4`, single-threaded Lean/BLAS workers, calling `scripts/check.py`). |
| [`scripts/check.py`](../scripts/check.py) | Static source/metadata audit, topological 4-worker clean build, axiom check, `Interface.lean` execution, fresh `leanexport` generation, `compare.sh` invocation, and offline `--manifest` verification. |
| [`scripts/compare.sh`](../scripts/compare.sh) | Dual-kernel Lake Comparator replay inside `bubblewrap` using `con-ron --jobs=2 --verified` (SHA-256 pinned to Palomar's Lean 4.36.0 binary) and Lean's default kernel, without modifying `comparator.json`. |
| [`docs/verification/`](verification/) | Raw Linux VM verification logs (`verify.log`, `resources.log`, `format.log`), export hashes (`exports.sha256`), input manifest (`sources.sha256`), resource sampler (`measure.py`), and Palomar format checker (`palomar.py`). |
