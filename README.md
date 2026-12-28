# Finite-Temperature Excitonic Order and Counterflow Stiffness in Repulsive Spinless Fermion Bilayers

Consider two layers of spinless fermions on a finite directed graph $g = (X, E, w)$
(in particular, the full nearest-neighbor two-dimensional square and three-dimensional
simple cubic tori $\Lambda_S = \prod_{i} (\mathbb{Z} / S_i \mathbb{Z})$ with $S_i \ge 3$).
Let $c_{x,1}^\dagger, c_{x,1}$ and $c_{x,2}^\dagger, c_{x,2}$ denote canonical fermionic
creation and annihilation operators on layers $1$ and $2$ (all four on-site Fock states
are retained at every vertex $x \in X$). With real bond amplitudes $w_e \in \mathbb{R}$,
opposite intralayer hopping signs, Peierls bond phases $A_e, B_e \in \mathbb{R}$, and a
uniform repulsive interlayer on-site interaction $U > 0$, the full Fock-space Hamiltonian
is

$$
H_{\mathrm{full}}(g, U, A, B)
  = -\sum_{e \in E} \bigl(w_e e^{\mathrm{i} A_e} c_{\mathrm{dst}(e),1}^\dagger c_{\mathrm{src}(e),1} + \mathrm{h.c.}\bigr)
    +\sum_{e \in E} \bigl(w_e e^{\mathrm{i} B_e} c_{\mathrm{dst}(e),2}^\dagger c_{\mathrm{src}(e),2} + \mathrm{h.c.}\bigr)
    +U \sum_{x \in X} n_{x,1} n_{x,2},
$$

with no interlayer tunneling, no pair-hopping or exchange terms, and no external bath.
In [`Challenge.lean`](Challenge.lean) and [`Exciton/Model.lean`](Exciton/Model.lean),
the second occupation bitset counts holes relative to a filled second layer, so the
canonical block `Sector X m` (`Fixed X m × Fixed X m`) carries exact physical electron
numbers $(m, V - m)$, where $V = \lvert X \rvert$ (verified in
[`Exciton/Sector.lean`](Exciton/Sector.lean)). Restricting $H_{\mathrm{full}}$ to this
canonical block yields the matrix $H(g, m, U, A, B)$, canonical partition function
$Z = \mathrm{Re}\,\mathrm{Tr}(e^{-\beta H})$, free energy $F = -\beta^{-1}\log Z$,
equal-time exciton correlation function for $b_x = c_{x,1}^\dagger c_{x,2}$,

$$
G(g, m, U, \beta, A; x, y)
  = \frac{\mathrm{Tr}\bigl(e^{-\beta H(g, m, U, A, A)}\, b_x b_y^\dagger\bigr)}{Z(g, m, U, \beta, A, A)},
$$

and finite-volume Peierls twist stiffness along real layer-twist vectors $r, s$ (placing
seam angle $S_i r_i$ on layer $1$ and $S_i s_i$ on layer $2$ across a single periodic
boundary cut normal to axis $i$):

$$
\Upsilon(w, m, U, \beta; r, s)
  = \frac{1}{V} \left.\frac{\mathrm{d}^2}{\mathrm{d} u^2}
    F\bigl(\mathrm{grid}(w), m, U, \beta, u\,A_{\mathrm{seam}}(r), u\,A_{\mathrm{seam}}(s)\bigr)\right\vert_{u = 0}.
$$

Under the exact unitary particle-hole transformation on layer $2$
($c_{x,2} \leftrightarrow h_x^\dagger$, verified algebraically in
[`Exciton/Duality.lean`](Exciton/Duality.lean)), $H(g, m, U, A, B)$ maps identically to
the spin-balanced ($N_\uparrow = N_\downarrow = m$) attractive spin-1/2 Hubbard
Hamiltonian with interaction $-U \sum_x n_{x,\uparrow} n_{x,\downarrow}$ (up to the
sector constant $+m U$), under which $b_x$ becomes the on-site singlet pair operator
$c_{x,\uparrow}^\dagger c_{x,\downarrow}^\dagger$, the in-phase bilayer twist $(A, A)$
becomes a spin twist, and the counterflow twist $(A, -A)$ becomes the electromagnetic
charge twist coupled to pairs.

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves ten public theorems
from first principles directly on finite canonical occupation matrices, using only Lean's
three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`):

**1. Unified finite-temperature excitonic order, 2D algebraic decay, counterflow stiffness, and same-coupling insulating contrast (`Exciton.bilayer_phases`).**
Fix dimension $n \in \lbrace 2, 3 \rbrace$, an interior filling margin
$0 < \omega \le 1/2$, a separation $\delta > 0$ from half filling, any finite
inverse-temperature ratio $B > 1$, and any rational imbalance $0 < p/q < 1$ with
$2p \ne q$. One fixes a finite periodic unit cell $P$, a base scaled inverse temperature
$b \ge 1$, and a repulsion cap $\Delta \in (0, 10^{-10}]$. Then for every
$0 < U \le \Delta$ there exists $u \in (0, h_{\ast}(q)]$ such that for every $0 < v \le u$
there exist a dispersive two-valued periodic hopping pattern $w$ with
$\mathrm{range}(w) = \lbrace 2, v \rbrace$ and strictly positive constants
$c, j, k, \alpha, \eta, g > 0$ satisfying the following bounds simultaneously on all
sufficiently large even cell repetitions $l \ge l_0$, all canonical fillings $m$ with
$\delta V \le \lvert 2m - V \rvert \le (1 - 2\omega) V$, and all inverse temperatures
$\beta > 0$ with $b \le \beta v^2 / U \le B b$:

| Observable | Volume-, filling-, and temperature-uniform bound |
| --- | --- |
| Counterflow stiffness ($n = 2, 3$, all $r \in \mathbb{R}^n$) | $\Upsilon(r, -r) \ge j \sum_i r_i^2$ |
| 3D excitonic long-range order (every $x \ne y$) | $\mathrm{Re}\,G(x, y) \ge c > 0$ |
| 3D correlation-matrix spectrum | $\sum_{x,y} \mathrm{Re}\,G(x, y) \ge \tfrac{1}{2} c V^2$ and an eigenvalue $\mu \ge \tfrac{1}{2} c V$ |
| 2D all-site algebraic bounds (every $x \ne y$, graph distance $d$) | $k (1 + d)^{-\eta} \le \mathrm{Re}\,G(x, y) \le \lvert G(x, y) \rvert \le (1 + d)^{-\alpha}$ |
| 2D distinct-cell pair lower bound (every cell pair $o \ne t$, cell distance $R$) | $\exists x \in \mathrm{cell}(o),\thinspace y \in \mathrm{cell}(t)$ with $\mathrm{Re}\,G(x, y) \ge g (1 + R)^{-10^{-8}}$ |
| 2D correlation-matrix spectrum ($P_0 = \lvert \mathrm{Point}(P) \rvert$) | An eigenvalue $\mu \ge g V / \bigl[2 P_0^2 (1 + 2 l)^{10^{-8}}\bigr]$ |

Simultaneously, on the exact same physical tori of side lengths $S_i = 2 q l P_i$
(for all sufficiently large integers $l$) and at the exact rational canonical filling
$m q = V p$ (whether or not $p/q$ lies inside the initial $(\omega, \delta)$ window),
all ordered bounds above persist for $w$, while reorganizing the strong bonds of
amplitude $2$ into the explicit dispersive two-valued dimer pattern `dimerAt` on the
identical torus and at identical $(U, v, m)$ yields an all-temperature exciton insulator:
$\lvert G(x, y) \rvert \le 512 \cdot 2^{-k}$ whenever the site distance is at least
$(k + 2)\sum_i P_{\mathrm{dim}, i}$ for every $\beta \ge 0$, and
$\lvert \Upsilon(r, s) \rvert \le (3/4)^l$ for every $\beta > 0$ and all twists
$r, s \in [-1, 1]^I$ (both in-phase and counterflow).

**2. All-temperature, zero-temperature, and multi-sector charge-gap characterization of the rational-filling insulator (`Exciton.all_temperatures`, `Exciton.insulating_ground`, `Exciton.plateau_energies`).**
For any $0 < p < q$ with $2p \ne q$, dimension $2 \le d \le 3$, axis $a$, repulsion
$0 < U \le 10^{-10}$, and weak hopping $0 < h \le h_{\ast}(q)$, the $2q$-site periodic dimer
pattern `pattern a p q 2 h` is two-valued and dispersive, satisfies
$\lvert G(x, y) \rvert \le 512 \cdot 2^{-R}$ and uniform mode-occupation bound
$\lvert \mu \rvert \le 27648\,q$ for all $\beta \ge 0$, has exponentially vanishing
stiffness $\lvert \Upsilon(r, s) \rvert \le (3/4)^n$ for all $\beta > 0$ across fixed
aspect ratios $n \le N_i \le K n$, has a unique canonical ground state with spectral gap
at least $1/2000$ whose ground curvature equals the $\beta \to \infty$ cooling limit and
is bounded by $6 V^2 / 4^n$, and satisfies explicit multi-sector energy penalties across
all electron-hole sectors $(n, V - r)$ with a single-particle charge gap at least
$23 U / 32$ whenever $h \le U / 10^{15}$.

**3. General canonical inequalities, planar upper bounds, local transport, dispersion, bipartite ground multiplets, and interior charge gaps (`Exciton.canonical_response`, `Exciton.plane_bounds`, `Exciton.fixed_distance`, `Exciton.no_flat_bands`, `Exciton.ground_multiplet`, `Exciton.interior_charge`).**
Independent of any specific cell geometry, the formalization proves canonical correlation
nonnegativity and twist dominance, namely $F(A, A) \le F(A, -A)$ and
$\mathrm{curv}(A, A) \le \mathrm{curv}(A, -A)$, on arbitrary proper graphs, uniform 2D
all-temperature McBryan-Spencer decay $(1 + d)^{-[128(1 + \beta t)]^{-1}}$ and
sub-extensive mode occupations $o(V)$ across arbitrary aspect ratios, volume-independent
strictly positive fixed-distance correlation floors $c^{16^d}$, absence of flat bands for
every two-valued periodic pattern, exact bipartite ground-state energy windows and
extensive staggered correlation sums, and uniform interior charge gaps for arbitrary
weakly coupled packings of finitely many strong-island types.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Verification](docs/Verification.md) · [Metadata](formalization.yaml) ·
[Citation](CITATION.cff)

## Verified theorems

[`comparator.json`](comparator.json) lists all ten public comparison targets in the
`Exciton` namespace checked by Lake Comparator. [`Challenge.lean`](Challenge.lean)
(509 physical lines, 23,857 bytes) imports only pinned `Mathlib` and states the ten
theorems with one deliberate `sorry` placeholder each. [`Solution.lean`](Solution.lean)
proves all ten targets from [`Exciton/`](Exciton/) without importing `Challenge.lean`,
contains zero `sorry` placeholders, and depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`bilayer_phases`](Challenge.lean#L498) | Unified 2D/3D finite-temperature excitonic order, 2D two-sided algebraic decay and distinct-cell $10^{-8}$ lower bound, correlation-matrix eigenvalue lower bounds, positive counterflow stiffness, and identical-box rational-filling insulating contrast. | [Solution](Solution.lean#L18) |
| [`canonical_response`](Challenge.lean#L499) | For every proper graph, $m \le V$, $U \ge 0$, $\beta > 0$, and bond phases $A, B$: strict positivity $Z > 0$, $C^2$ smoothness of $s \mapsto F(s A, s B)$, $G(x, y) \ge 0$ (real and nonnegative), $F(A, A) \le F(A, -A)$, and $\mathrm{curv}(A, A) \le \mathrm{curv}(A, -A)$. | [Solution](Solution.lean#L20) |
| [`plane_bounds`](Challenge.lean#L500) | Uniform 2D McBryan-Spencer upper bound $\lvert G(x, y) \rvert \le (1 + d)^{-[128(1 + \beta t)]^{-1}}$ and $o(V)$ bound on every correlation-matrix eigenvalue across all side lengths $S_i \ge 3$, fillings $m$, repulsions $U$, and fields $A$. | [Solution](Solution.lean#L22) |
| [`fixed_distance`](Challenge.lean#L501) | Volume-independent strictly positive correlation floor $c^{16^d} \le \mathrm{Re}\,G(x, y)$ at every distinct pair of graph distance $d$ on $d$-dimensional tori with two-valued hopping $\lbrace a, h \rbrace$ and non-degenerate filling $m(V - m) \ge p V^2$. | [Solution](Solution.lean#L24) |
| [`no_flat_bands`](Challenge.lean#L502) | Every two-valued positive periodic hopping pattern on a torus has no flat single-particle band in either layer along any coordinate axis (at most $2 \lvert \mathrm{Point}(P) \rvert$ unit-circle Bloch phases for fixed energy and transverse phases). | [Solution](Solution.lean#L26) |
| [`all_temperatures`](Challenge.lean#L503) | All-temperature rational-filling insulator for `pattern a p q 2 h` with $0 < U \le 10^{-10}$ and $0 < h \le h_{\ast}(q)$: exponential clustering $\lvert G(x, y) \rvert \le 512 \cdot 2^{-R}$, uniform eigenvalue bound $\lvert \mu \rvert \le 27648\,q$, and stiffness bound $\lvert \Upsilon(r, s) \rvert \le (3/4)^n$ for all $\beta > 0$. | [Solution](Solution.lean#L28) |
| [`insulating_ground`](Challenge.lean#L504) | Unique canonical ground state with gap at least $1/2000$ for the rational-filling insulator, $\beta \to \infty$ convergence of $G$ to a $512 \cdot 4^{-R}$-clustered ground correlation, and equality of the second derivative of the ground energy with the $\beta \to \infty$ stiffness limit (bounded by $6 V^2 / 4^n$). | [Solution](Solution.lean#L30) |
| [`plateau_energies`](Challenge.lean#L505) | Multi-sector energy lower bounds comparing all $(n, V - r)$ sectors against $(m, V - m)$ for the rational-filling insulator, plus two-slope energy bounds and single-particle charge gap $E(n, r) + E(k, l) - 2 E(m, m) \ge 23 U / 32$ when $h \le U / 10^{15}$. | [Solution](Solution.lean#L32) |
| [`ground_multiplet`](Challenge.lean#L506) | On any connected bipartite graph with positive hoppings, $U > 0$, and $\lvert L^c \rvert \le \lvert L \rvert$: exact canonical ground-energy window $[\lvert L^c \rvert, \lvert L \rvert]$, existence of the $\beta \to \infty$ ground correlation matrix $M$, exact signed sum $((k + 1) - \lvert L^c \rvert)(\lvert L \rvert - k)$, and extensive bulk correlation sum $\ge \rho^2 V^2$. | [Solution](Solution.lean#L34) |
| [`interior_charge`](Challenge.lean#L507) | Uniform single-particle charge gap $\ge 2\nu$ and sector-imbalance energy lower bound for arbitrary weakly coupled packings of finitely many strong-island types at bounded inter-island port degree $d$ and interior filling margin $p$. | [Solution](Solution.lean#L36) |

## Reading the specification

All ten theorems are formulated directly in terms of finite-dimensional matrix
exponentials, traces, eigenvalues, and derivatives in [`Challenge.lean`](Challenge.lean),
with no external statistical-mechanics axioms.

| Component | Anchor in `Challenge.lean` | Meaning |
| --- | --- | --- |
| Fermionic Fock space and Hamiltonian | [`Challenge.lean#L19-L82`](Challenge.lean#L19-L82) | `Fock`, `Sector`, `Net`, `jw`, `create`, `destroy`, `hop`, `exciton`, `full`, `H`, `heat`, `Z`, `G`, `free`, `curvature`, `Proper`. |
| Periodic tori, twists, and Bloch operator | [`Challenge.lean#L90-L130`](Challenge.lean#L90-L130) | `Point`, `Edge`, `grid`, `Box`, `cell`, `within`, `distance`, `repeatCell`, `TwoValues`, `seam`, `angle`, `stiffness`, `bloch`, and `Plateau.{period,count,strong,pattern,filling}`. |
| Multi-sector energies, graphs, and islands | [`Challenge.lean#L134-L246`](Challenge.lean#L134-L246) | `Cold.{jointH,penalty,OneParticle,edgeField,scale,threshold}`, `Spread.Walk`, `Magnet.{Connected,color,Alternating}`, `Embed.{Island,Layout,repeatAt}`, and `insulatorCutoff`. |
| Ordered/insulating phase predicates | [`Challenge.lean#L403-L496`](Challenge.lean#L403-L496) | `dimerAt`, `physicalRange`, `Dark`, `OrderedBox`, `StiffBox`, `BrightBox`, `ModeFloor`, `ModeBox`, `PlanarBox`, `PhaseBox`, `PhaseWindow`, `CommonPhases`, `BilayerPhases`. |

## Scope and limitations

* **Finite-period bond modulation.** Both the ordered pattern $w$ and the insulating
  dimer pattern use finite periodic unit cells on the full nearest-neighbor square and
  simple cubic lattices with two positive hopping magnitudes $\lbrace 2, v \rbrace$.
  Extension of the finite-temperature ordered theorems to a spatially uniform single-site
  lattice ($v = 2$) is not claimed here.
* **Temperature range and exponents.** In `Exciton.bilayer_phases`, the scaled inverse
  temperature $\beta v^2 / U$ ranges over any prescribed finite ratio $[b, B b]$ ($B > 1$);
  no unbounded low-temperature ray $\beta \to \infty$, sharp critical temperature, universal
  stiffness jump, or exact critical exponent is claimed. In 2D, the all-site lower
  exponent $\eta = 10^{-8} \cdot 16^{5 \sum_i P_i}$ includes intracell endpoint-transport
  overhead, is larger than the distinct-cell pair exponent $10^{-8}$, and does not match
  the McBryan-Spencer upper exponent $\alpha = [128(1 + 2 B b U / v^2)]^{-1}$.
* **Weak-coupling regime for the insulator.** The rational-filling insulator theorems hold
  for $0 < U \le 10^{-10}$ and $0 < h \le h_{\ast}(q)$ (with the single-particle charge gap
  $23 U / 32$ requiring $h \le U / 10^{15}$), rather than arbitrary $U / t$.

## Quick offline verification

To verify all 2,331 cryptographic input digests, Palomar v0.4 metadata, and comparator
configuration offline without invoking Lean:

```bash
python3 -B scripts/check.py --manifest
sha256sum -c --quiet docs/verification/sources.sha256
```

Full Linux x86-64 reproduction steps (single-pass clean build of all 2,318 buildable
modules, 21,771-declaration interface/axiom audit, and dual-kernel Lake Comparator replay
with `con-ron --jobs=2 --verified` and Lean 4.36.0's default kernel) and measured resource
logs are documented in [`docs/Verification.md`](docs/Verification.md).
