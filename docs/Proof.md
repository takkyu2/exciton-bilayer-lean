# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Verification](Verification.md)

This guide traces the proof architecture of all ten public theorems in
[`Solution.lean`](../Solution.lean) directly from the Lean 4 source modules in
[`Exciton/`](../Exciton/).

## 1. Microscopic bilayer, particle-hole duality, and canonical positivity

[`Exciton/Model.lean`](../Exciton/Model.lean) constructs the two-layer fermionic Fock
space `Fock X = Finset X × Finset X` with Jordan-Wigner strings `jw`, creation operators
`create`, annihilation operators `destroy`, intralayer hopping `hop`, and exciton
creation `exciton x = create x false * destroy x true`. Layer $2$ is encoded in the hole
basis relative to a filled second layer while retaining all four on-site states;
[`Exciton/CAR.lean`](../Exciton/CAR.lean) verifies the canonical anticommutation
relations and [`Exciton/Sector.lean`](../Exciton/Sector.lean) (`particle_numbers`)
proves that `Sector X m` has exact physical electron counts $(m, V - m)$, where
$V = \lvert X \rvert$.

On any proper graph, where $g.\mathrm{dst}(e) \ne g.\mathrm{src}(e)$ for every edge $e$,
[`Exciton/Duality.lean`](../Exciton/Duality.lean) (`H_pair`, `generator_eq`, `heat_pair`)
rewrites the canonical block Hamiltonian as

$$
H(g, m, U, A, B)
  = -\bigl(K(g, m, A) \otimes 1 + 1 \otimes K(g, m, -B)\bigr)
    + U\Bigl(m \cdot 1 - \sum_{x \in X} n_x \otimes n_x\Bigr),
$$

where $K(g, m, A)$ is the single-species $m$-particle hopping matrix with Peierls phase
$A$ and $n_x = O(m, x, x)$ is the $m$-particle number operator. Thus the opposite-sign
repulsive bilayer maps identically to the spin-balanced attractive spin-1/2 Hubbard
model. Because $\overline{K(g, m, A)} = K(g, m, -A)$ and $n_x$ is real, the generator
$-\beta H(g, m, U, A, B)$ takes the Kramers-paired Gram-positive form for $U \ge 0$ and
$\beta \ge 0$. [`Exciton/Positivity.lean`](../Exciton/Positivity.lean) (`heat_gram`,
`G_nonneg`, `flux_dominance`, `free_dominance`) and
[`Exciton/PublicBounds.lean`](../Exciton/PublicBounds.lean) (`response_proof`) deduce
`Exciton.canonical_response`: strict positivity $Z > 0$, $C^2$ smoothness of
$s \mapsto F(s A, s B)$, real nonnegativity $G(x, y) \ge 0$, partition dominance
$Z(A, -A) \le Z(A, A)$, free-energy inequality $F(A, A) \le F(A, -A)$, and curvature
comparison $\mathrm{curv}(A, A) \le \mathrm{curv}(A, -A)$.

On any bipartite graph with sublattice bipartition $L$,
[`Exciton/MirrorResponse.lean`](../Exciton/MirrorResponse.lean) proves the exact
particle-hole reflection relating complementary fillings $m$ and $V - m$:
$Z_m(A, B) = Z_{V-m}(A, B)$, identical twist curvatures, and
$\mathrm{Re}\,G_m(0; x, y) = \mathrm{Re}\,G_{V-m}(0; x, y)$ for all $x \ne y$.

## 2. Planar algebraic upper bounds, fixed-distance floors, and dispersion

* **2D McBryan-Spencer upper bound and $o(V)$ occupations (`Exciton.plane_bounds`).**
  [`Exciton/Gauge.lean`](../Exciton/Gauge.lean) applies a real complex-gauge similarity
  transformation $e^{\sum_x u_x n_{x,1}}$ acting solely on layer $1$ (`loss_H`,
  `gauge_bound`, `gauge_dirichlet`), which leaves the interlayer interaction and layer $2$
  invariant while shifting $b_x b_y^\dagger$ by $e^{u_x - u_y}$. Choosing a radial
  harmonic shell profile ([`Exciton/Plane.lean`](../Exciton/Plane.lean),
  [`Exciton/Radial.lean`](../Exciton/Radial.lean),
  [`Exciton/Power.lean`](../Exciton/Power.lean),
  [`Exciton/Chart.lean`](../Exciton/Chart.lean)) yields
  $\lvert G(x, y) \rvert \le (1 + d)^{-[128(1 + \beta t)]^{-1}}$ uniformly in $U$, $m$,
  $A$, and rectangular aspect ratios $S_i \ge 3$. Splitting the row sum into a ball of
  radius $k$ and its exterior ([`Exciton/Occupation.lean`](../Exciton/Occupation.lean),
  [`Exciton/Planar.lean`](../Exciton/Planar.lean)) bounds every eigenvalue of the
  correlation matrix by $o(V)$.
* **Fixed-distance local floors (`Exciton.fixed_distance`).**
  [`Exciton/MoveEnd.lean`](../Exciton/MoveEnd.lean) (`edge_move`) establishes a
  one-step local endpoint-transport inequality along any positive hopping edge
  $\langle x, v \rangle$ ($v \ne y$):
  $\mathrm{Re}\,G(v, y) \le L(\beta, U, a, h, d)\,\bigl(\mathrm{Re}\,G(x, y)\bigr)^{1/16}$,
  proved directly from the finite-temperature Gibbs trace without spectral truncation.
  Iterating along a shortest lattice path from a positive nearest-neighbor floor yields
  [`Exciton/DistanceFloor.lean`](../Exciton/DistanceFloor.lean) (`finite_distance`),
  giving $c^{16^d} \le \mathrm{Re}\,G(x, y)$ uniformly in volume for all fillings with
  $m(V - m) \ge p V^2$.
* **Absence of flat bands (`Exciton.no_flat_bands`).**
  [`Exciton/Bloch.lean`](../Exciton/Bloch.lean) (`translation_det`, `disperses`,
  `two_layers`) proves that for every periodic hopping pattern with all weights nonzero
  (in particular, any `TwoValues w t h`), the weighted translation operator along each
  axis $a$ is invertible; the determinant of the Bloch pencil along $u = e^{\mathrm{i} k_a}$
  is therefore a nonzero Laurent polynomial of degree at most $2 \lvert \mathrm{Point}(P) \rvert$,
  ruling out flat bands in either layer along every coordinate line.

## 3. All-temperature insulator, zero-temperature isolation, and charge-plateau gaps

For any rational filling $0 < p/q < 1$ with $2p \ne q$ and axis $a$, `Plateau.pattern`
places $2\min(p, q - p)$ disjoint strong dimers of amplitude $2$ inside a $2q$-site
one-dimensional unit cell along axis $a$, leaving $2\lvert q - 2p \rvert \ge 2$ monomer
sites coupled only by weak hopping $h$ on all remaining nearest-neighbor edges. At
$h = U = 0$ and canonical filling $m = 2p \prod_i N_i$, the $2p$ electrons per cell
completely fill either the $2p$ dimer bonding orbitals ($2p < q$) or all $2(q - p)$
dimer bonding orbitals plus all $2(2p - q)$ monomer orbitals ($2p > q$), creating a
macroscopic single-particle band gap of size $2$ with unique canonical ground state.

* **High-temperature regime ($\beta \le \beta_0 = 10^9 q$).**
  A convergent weak-bond cluster expansion across cell boundaries
  ([`Exciton/Decay.lean`](../Exciton/Decay.lean)) proves exponential decay of $G(x, y)$
  and exponential smallness of both in-phase and counterflow stiffnesses whenever
  $0 < h \le h_{\ast}(q)$.
* **Low-temperature regime ($\beta \ge \beta_0 = 10^9 q$).**
  Passing to the dimer bonding/antibonding orbital basis, a complex-trace and local
  canonical Fourier projection analysis ([`Exciton/Insulator.lean`](../Exciton/Insulator.lean))
  proves $\lvert G(x, y) \rvert \le 512 \cdot 4^{-R}$ and stiffness bound
  $6 V^2 \cdot 4^{-n}$ uniformly for all $\beta \ge \beta_0$ and $\lvert h \rvert, \lvert U \rvert \le 10^{-10}$.
  Matching the two regimes at $\beta_0$ proves `Exciton.all_temperatures`
  ([`Exciton/PublicPlateau.lean`](../Exciton/PublicPlateau.lean)), including the uniform
  mode bound $\lvert \mu \rvert \le 27648\,q$ ([`Exciton/Occupation.lean`](../Exciton/Occupation.lean)).
* **Zero-temperature limit and charge-plateau gaps.**
  [`Exciton/Padlock.lean`](../Exciton/Padlock.lean) proves uniqueness of the canonical
  ground state with spectral gap $\ge 1/2000$; [`Exciton/GroundResponse.lean`](../Exciton/GroundResponse.lean)
  identifies the second derivative of the ground energy with the $\beta \to \infty$ limit
  of the finite-temperature stiffness (`Exciton.insulating_ground`). Comparing across all
  independent particle-number sectors $(n, V - r)$ via local vacuum-projection bounds and
  tilted chemical-potential continuity ([`Exciton/SingleCharge.lean`](../Exciton/SingleCharge.lean),
  [`Exciton/TwoSlopes.lean`](../Exciton/TwoSlopes.lean)) yields `Exciton.plateau_energies`,
  including the two-slope lower bound and the single-particle charge gap $\ge 23 U / 32$
  for $h \le U / 10^{15}$.

## 4. Bipartite ground multiplets and uniform interior charge gaps

On any connected bipartite graph with positive hoppings, $U > 0$, and bipartition
$\lvert L^c \rvert \le \lvert L \rvert$, the pseudospin raising operator commutes with
the zero-field Hamiltonian (equivalently, the Lieb spin-reflection-positivity multiplet).
[`Exciton/SpinRange.lean`](../Exciton/SpinRange.lean) proves that the canonical ground
energy attains its global minimum precisely on the closed interval
$\lvert L^c \rvert \le m \le \lvert L \rvert$, while
[`Exciton/Subspace.lean`](../Exciton/Subspace.lean) evaluates the exact staggered
correlation sum $\sum_{x,y} \chi_L(x) \chi_L(y) M(x, y) = (k + 1 - \lvert L^c \rvert)(\lvert L \rvert - k)$
and deduces the extensive unsigned bulk lower bound $\rho^2 V^2$ (`Exciton.ground_multiplet`).

For arbitrary packings assembled from a finite list of connected bipartite strong islands
coupled by crossing weak bonds of bounded port degree $d$ and amplitude $\lvert t \rvert \le \varepsilon$,
[`Exciton/ChargeFamily.lean`](../Exciton/ChargeFamily.lean) (`uniform_gap`) and
[`Exciton/PublicMagnet.lean`](../Exciton/PublicMagnet.lean) (`interior_proof`) prove
`Exciton.interior_charge`: throughout any interior filling margin $p$, the sector
imbalance cost satisfies $D(n, k) \ge 2\nu \lvert n - k \rvert - \nu(\lvert n - m \rvert + \lvert k - m \rvert)$
and every single-particle addition plus removal costs at least $2\nu > 0$, uniformly in
the number of islands and contact graph.

## 5. Ordered unit cell, virtual superexchange, and canonical angular representation

To obtain finite-temperature excitonic order in canonical sectors $(m, V - m)$ across an
arbitrary interior filling window $\delta \le \lvert 2m/V - 1 \rvert \le 1 - 2\omega$ and
arbitrary finite inverse-temperature ratio $b \le \beta v^2 / U \le B b$, the proof
constructs a rectangular periodic unit cell $\Omega_{s,r}$ of dimensions
$P_x = 16 s r + 1$, $P_y = 16 s r + 2$ (and $P_z = 16 s r + 1$ in 3D), parameterized by
integers $s \ge 8$ and $r \ge 1$ ([`Exciton/GridFrame.lean`](../Exciton/GridFrame.lean),
[`Exciton/GridPack.lean`](../Exciton/GridPack.lean),
[`Exciton/GridForest.lean`](../Exciton/GridForest.lean)):

1. **Two mirror-symmetric subdivided trees (`Wood`).** Placed on opposite sides of the
   central mirror plane $y = 0 \leftrightarrow y = 1$, each tree has arms of length
   $8 s r$ reaching every cell face, with $2 r$ one-edge leaves attached at odd lattice
   positions $2 s - 1 + 4 s j$ ($0 \le j < 2 r$, spaced by $4 s$ along each arm)
   ([`Exciton/FanSize.lean`](../Exciton/FanSize.lean),
   [`Exciton/GridRim.lean`](../Exciton/GridRim.lean)). Every tree has controlled
   sublattice imbalance (scaling linearly with $r$), so by `GroundMultiplet` and
   [`Exciton/TreeCharge.lean`](../Exciton/TreeCharge.lean) it forms a charge-gapped local
   pseudospin multiplet of large effective spin $S \propto r$.
2. **Dimer buffer (`Duo`) and internal singleton reservoir (`Lone`).** Sites adjacent to
   the tree arms and faces (including off-cross mirror-plane pairs in 3D) are paired into
   gapped strong dimers (`Duo`, [`Exciton/GridDuo.lean`](../Exciton/GridDuo.lean)), while
   the bulk of the remaining sites are isolated monomers (`Lone`, holding no strong bonds)
   occupying a fraction at least $1 - \omega$ of the entire unit cell
   ([`Exciton/TrayGeometry.lean`](../Exciton/TrayGeometry.lean),
   [`Exciton/TrayLevels.lean`](../Exciton/TrayLevels.lean)). Because these singletons
   belong to the same physical lattice, they absorb the canonical filling $m / V$ while a
   unique local chemical tilt $F \in [\delta / (2 B b (1 + (2 s)^3)), 128 / \omega]$
   (applied through the scaled product $a F$) locks the cell average magnetization onto
   $\lvert 2m/V - 1 \rvert$ with Gaussian-controlled characteristic function across the
   whole filling window
   ([`Exciton/FanBalance.lean`](../Exciton/FanBalance.lean),
   [`Exciton/TrayModel.lean`](../Exciton/TrayModel.lean),
   [`Exciton/TideWindow.lean`](../Exciton/TideWindow.lean)).
3. **Second-order superexchange and fixed-number Fourier extraction.** Projecting onto the
   charge-neutral low-energy sector via local Schrieffer-Wolff conjugation and circuit
   expansions, second-order virtual hopping $O(v^2 / U)$ across the central mirror plane
   and cell boundaries generates an effective ferromagnetic XY coupling of strength
   $\propto \beta v^2 / U$ along every lattice axis, with directional anisotropy bounded
   by $4 \times 10^7$ ([`Exciton/CubicScale.lean`](../Exciton/CubicScale.lean)). Exact
   double Fourier sums project onto the fixed canonical counts $(m, V - m)$ directly at
   fixed cell angles, passing to a positive unmarked cosine-kernel angular weight carrying
   controlled complex marked insertions.

## 6. Multiscale integer vortices, 3D ODLRO, 2D algebraic decay, and counterflow stiffness

From the marked cosine-kernel angular representation, the proof executes a multiscale
Fröhlich-Spencer integer-vortex decomposition on the cell torus
([`Exciton/VortChoose.lean`](../Exciton/VortChoose.lean)) with length scales
$r_n = 16^n$, tracking the last merge scale $t$ and controlling neutral clusters by local
primitives and charged vortex clusters by an annular energy lower bound $1/484$ without
truncating winding numbers or vortex counts:

* **Three-dimensional ODLRO ([`Exciton/DriftAll.lean`](../Exciton/DriftAll.lean), [`Exciton/CubicScale.lean`](../Exciton/CubicScale.lean)).**
  In $d = 3$, integrating out bulk real gradients against two fixed cell endpoints gives a
  distance-independent lower bound $1/2$ on the signed cell contrast. Moving from the
  unsigned tree sum ([`Exciton/CalmVolume.lean`](../Exciton/CalmVolume.lean)) to every
  distinct physical site pair $(x, y)$ via at most $5 \sum_i P_i$ endpoint-transport steps
  (`MoveEnd`) produces the uniform positive constant `cubicFloor d s r U 2 v`.
* **Two-dimensional algebraic lower bounds ([`Exciton/JettyAverage.lean`](../Exciton/JettyAverage.lean), [`Exciton/JettyPower.lean`](../Exciton/JettyPower.lean), [`Exciton/JettyAll.lean`](../Exciton/JettyAll.lean), [`Exciton/BeaconSeed.lean`](../Exciton/BeaconSeed.lean), [`Exciton/BeaconScale.lean`](../Exciton/BeaconScale.lean)).**
  In $d = 2$, the Fröhlich-Spencer charged-ring expansion maintains a multiplicative
  per-scale upkeep factor $1 + 10^{-9} \le 2^{10^{-8}}$ across $\mathrm{scaleRank}(R)$
  dyadic scales ([`Exciton/TwinRank.lean`](../Exciton/TwinRank.lean)), yielding the
  distinct-cell pair bound $\mathrm{Re}\,G(x, y) \ge g (1 + R)^{-10^{-8}}$ with
  $g = (1/10) / [4(4 s + 1)]^2$ (`seedFloor s`) without intracell endpoint transport.
  Applying endpoint transport to reach arbitrary distinct physical sites gives
  $k (1 + d)^{-\eta}$ with $\eta = 10^{-8} \cdot 16^{5 \sum_i P_i}$ (`planarPower`),
  paired with the McBryan-Spencer upper bound $(1 + d)^{-\alpha}$ at
  $\alpha = [128(1 + 2 B b U / v^2)]^{-1}$ ([`Exciton/BeaconUpper.lean`](../Exciton/BeaconUpper.lean)).
* **Positive counterflow stiffness ([`Exciton/MeltLocal.lean`](../Exciton/MeltLocal.lean), [`Exciton/MeltModel.lean`](../Exciton/MeltModel.lean)).**
  Controlling the second finite difference of the number-projected free energy under a
  counterflow seam twist $(\rho, -\rho)$ and passing to the genuine second derivative at
  zero yields $\Upsilon(\rho, -\rho) \ge j \sum_i \rho_i^2$ with
  $j = [4000 (B b U / v^2) \lvert \mathrm{Point}(P) \rvert]^{-1}$ (`stiffFloor`) in both
  $d = 2$ and $d = 3$.
* **Correlation-matrix eigenvalue floors and same-box insulating comparison ([`Exciton/BeaconPeak.lean`](../Exciton/BeaconPeak.lean), [`Exciton/BeaconSum.lean`](../Exciton/BeaconSum.lean), [`Exciton/BeaconLaws.lean`](../Exciton/BeaconLaws.lean), [`Exciton/BeaconWindow.lean`](../Exciton/BeaconWindow.lean), [`Exciton/BeaconMatch.lean`](../Exciton/BeaconMatch.lean), [`Exciton/BeaconModel.lean`](../Exciton/BeaconModel.lean)).**
  Using Hermiticity and pointwise nonnegativity of $G$, the Rayleigh quotient of the
  uniform vector bounds the largest correlation-matrix eigenvalue below by $\tfrac{1}{2} c V$
  in 3D and $g V / [2 P_0^2 (1 + 2 l)^{10^{-8}}]$ in 2D. Finally, `bilayer_proof` widens
  $(\omega, \delta)$ internally to include any prescribed rational $p / q$ ($2p \ne q$),
  selects a single unit cell and coupling pair $(U, v)$ within both the ordered window and
  $h_{\ast}(q)$, restricts back to the original $(\omega, \delta)$ window, and compares both
  patterns on the identical $2 q l$-cell torus at exact filling $m q = V p$.
