module

public import Exciton.Planar
public import Exciton.Particle
public import Exciton.DistanceFloor
public import Exciton.ChargeFamily
public import Exciton.TwoSlopes

/-! Closed statements using only physical observables, finite graph data and explicit constants. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology Torus Torus.Plateau Cold
open scoped ComplexOrder ComplexConjugate

open Magnet

/-- Permitted weak hopping, independent of the box and temperature. -/
def insulatorCutoff (q : ℕ) : ℝ :=
  min scale (1 / (216 * (((24*q : ℕ) : ℝ) + 2) + 1) / (12 * threshold q))

/-- Positivity of the exciton correlation and comparison of the two physical twists. -/
def CanonicalResponse : Prop :=
  ∀ (X E : Type) [Fintype X] [DecidableEq X] [Fintype E] (g : Net X E),
  (∀ e, g.dst e ≠ g.src e) → ∀ m, m ≤ Fintype.card X → ∀ U β : ℝ, 0 ≤ U → 0 < β →
  ∀ A B : E → ℝ, 0 < Z g m U β A B ∧
    ContDiff ℝ 2 (fun s : ℝ => free g m U β (s • A) (s • B)) ∧
    (∀ x y : X, 0 ≤ G g m U β A x y) ∧
    free g m U β A A ≤ free g m U β A (-A) ∧
    curvature g m U β A A ≤ curvature g m U β A (-A)

/-- An explicit power upper bound and a uniform bound on every occupation. -/
def PlaneBounds : Prop :=
  ∀ t β : ℝ, 0 ≤ t → 0 ≤ β → ∀ ε : ℝ, 0 < ε →
  ∃ V₀ : ℕ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = 2 →
    ∀ (S : ι → ℕ) [∀ i, NeZero (S i)], (∀ i, 3 ≤ S i) →
    ∀ w : Edge S → ℝ, (∀ e, |w e| ≤ t) → ∀ m, m ≤ Fintype.card (Point S) →
    ∀ U : ℝ, ∀ A : Edge S → ℝ,
      (∀ x y, ‖G (grid w) m U β A x y‖ ≤
        (1 + (distance x y:ℝ)) ^ (-(1 / (128 * (1 + β*t))))) ∧
      (V₀ ≤ Fintype.card (Point S) → ∀ μ : ℂ, ∀ v, v ≠ 0 →
        Matrix.of (G (grid w) m U β A) *ᵥ v = μ • v →
          ‖μ‖ < ε * Fintype.card (Point S))

/-- Uniform in the graph and the volume, for each specified distance. -/
def LocalFloor : Prop :=
  ∀ d : ℕ, ∀ a h U β p : ℝ, 0 < h → h < a → 0 < U → 0 < β → 0 < p →
  ∃ c : ℝ, 0 < c ∧
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = d →
    ∀ (S : ι → ℕ) [∀ i, NeZero (S i)], (∀ i, 3 ≤ S i) →
    ∀ w : Edge S → ℝ, TwoValues w a h → ∀ m, m ≤ Fintype.card (Point S) →
    (Fintype.card (Point S):ℝ)^2 * p ≤ ((Fintype.card (Point S):ℝ)-m)*m →
    ∀ x y, x ≠ y → c^(16^distance x y) ≤ (G (grid w) m U β 0 x y).re

/-- Neither layer has a flat band, even along a single coordinate line. -/
def Dispersive {ι : Type} [DecidableEq ι] [Fintype ι] {P : ι → ℕ}
    [∀ i, NeZero (P i)] (w : Edge P → ℝ) :=
  ∀ (a : ι) (k : ι → ℂ) (E : ℂ) (σ : ℝ), σ ∈ ({-1,1} : Set ℝ) →
    ∃ T : Finset ℂ, T.card ≤ 2 * (∏ i, P i) ∧ ∀ u : ℂ, ‖u‖ = 1 →
      ∀ v : Point P → ℂ, v ≠ 0 →
        bloch (σ • w) (Function.update k a u) *ᵥ v = E • v → u ∈ T

def TwoBandSigns : Prop :=
  ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (P : ι → ℕ) [∀ i, NeZero (P i)]
    (w : Edge P → ℝ) (t h : ℝ), TwoValues w t h → Dispersive w

/-- The weak hopping and the repulsion are fixed before the temperature and the box. -/
def AllTemperatures : Prop :=
  (0 < scale ∧ ∀ q : ℕ, ∀ [NeZero q], 0 < insulatorCutoff q) ∧
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ 3 →
  ∀ (a : ι) (h U : ℝ), 0 < h → h ≤ insulatorCutoff q → 0 < U → U ≤ scale →
  let P := period a q
  let w := pattern a p q 2 h
  TwoValues w 2 h ∧ Dispersive w ∧
  (∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    let W := repeatCell P N w
    let m := filling p N
    let V := Fintype.card (Box P N)
    m * q = V * p ∧ 0 < m ∧ m < V ∧ TwoValues W 2 h ∧
    ∀ β : ℝ, 0 ≤ β →
      (∀ x y, ‖G (grid W) m U β 0 x y‖ ≤ 512 / 2^distance (cell P N x) (cell P N y)) ∧
      (∀ μ : ℂ, ∀ v, v ≠ 0 → Matrix.of (G (grid W) m U β 0) *ᵥ v = μ • v →
        ‖μ‖ ≤ 27648 * (q:ℝ))) ∧
  (∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (N : ι → ℕ) [∀ i, NeZero (N i)],
    (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ β : ℝ, 0 < β → ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      |stiffness (repeatCell P N w) (filling p N) U β r s| ≤ (3/4:ℝ)^n)

/-- The zero-temperature energy is defined spectrally, independently of the cooling limit. -/
def InsulatingGround : Prop :=
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ 3 →
  ∀ (a : ι) (h U : ℝ), 0 < h → h ≤ insulatorCutoff q → 0 < U → U ≤ scale →
  ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
  let P := period a q
  let S := fun i => P i * N i
  let w := repeatCell P N (pattern a p q 2 h)
  let m := filling p N
  let V := Fintype.card (Box P N)
  ∃ hH : ∀ A B, (H (grid w) m U A B).IsHermitian,
    let E := fun A B => sInf (Set.range (hH A B).eigenvalues)
    (∃ i, (hH 0 0).eigenvalues i = E 0 0 ∧
      ∀ j, i ≠ j → E 0 0 + 1/2000 ≤ (hH 0 0).eigenvalues j) ∧
    (∀ x y, ∃ c : ℂ, Tendsto (fun β => G (grid w) m U β 0 x y) atTop (𝓝 c) ∧
      ‖c‖ ≤ 512 / 4^distance (cell P N x) (cell P N y)) ∧
    ∀ n : ℕ, (∀ i, n ≤ N i) → ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
      let F := fun t : ℝ => E (t • seam S (angle S r)) (t • seam S (angle S s))
      let c := deriv (deriv F) 0 / V
      DifferentiableAt ℝ F 0 ∧ DifferentiableAt ℝ (deriv F) 0 ∧
      Tendsto (fun β => stiffness w m U β r s) atTop (𝓝 c) ∧
      |c| ≤ 6 * (V:ℝ)^2 / 4^n

/-- Compare every sector (n, V-r), including single-electron additions and removals. -/
def PlateauEnergies : Prop :=
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι], 2 ≤ Fintype.card ι → Fintype.card ι ≤ 3 →
  ∀ (a : ι) (h U : ℝ), 0 < h → h ≤ insulatorCutoff q → 0 < U → U ≤ scale →
  ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
  let P := period a q
  let g := grid (repeatCell P N (pattern a p q 2 h))
  let m := filling p N
  let V := Fintype.card (Box P N)
  ∃ hH : ∀ n r, (jointH g n r U).IsHermitian,
    let E := fun n r => sInf (Set.range (hH n r).eigenvalues)
    ∀ n r, n ≤ V → r ≤ V →
      E m m + penalty m n r (edgeField p q) ≤ E n r ∧
      (h ≤ U/1000000000000000 →
        let D := E n r - E m m - U/2*((n:ℝ)-r)
        U/32 * (edgeField p q * ((n:ℝ)+r-2*m)) + U/64 * |(n:ℝ)+r-2*m| +
          3*U/8 * |(n:ℝ)-r| ≤ D ∧
        (OneParticle m n r → 23*U/64 ≤ D) ∧
        (∀ k l, k ≤ V → l ≤ V → OneParticle m n r → OneParticle m k l →
          r+1 = n → k+1 = l → 23*U/32 ≤ E n r + E k l - 2*E m m))

/-- A ground-state statement. The energy window is exact on an arbitrary bipartite graph. -/
def GroundMultiplet : Prop :=
  ∀ (X E : Type) [Fintype X] [DecidableEq X] [Fintype E]
    (g : Net X E) (U : ℝ) (L : Finset X), Connected g U → Alternating g L →
  Lᶜ.card ≤ L.card →
  ∃ hH : ∀ n, (H g n U 0 0).IsHermitian,
    let e := fun n => sInf (Set.range (hH n).eigenvalues)
    ∀ m, m ≤ Fintype.card X →
      e Lᶜ.card ≤ e m ∧ (e m = e Lᶜ.card ↔ Lᶜ.card ≤ m ∧ m ≤ L.card) ∧
      ∃ M : X → X → ℂ, (∀ x y, Tendsto (fun β => G g m U β 0 x y) atTop (𝓝 (M x y))) ∧
        (∀ k, m = k+1 → Lᶜ.card ≤ k → k < L.card →
          ∑ x, ∑ y, (color L x * color L y) * M x y =
            ((k:ℂ)+1-Lᶜ.card)*(L.card-(k:ℂ))) ∧
        ∀ ρ : ℝ, 0 < ρ → Lᶜ.card + ρ * Fintype.card X ≤ (m:ℝ) →
          (m:ℝ) + ρ * Fintype.card X ≤ L.card →
          ρ^2 * (Fintype.card X:ℝ)^2 ≤ ∑ x, ∑ y, (M x y).re

/-- A single doping gap throughout an interior filling window. The number, types,
placement and contact graph of components can all vary after fixing the constants. -/
def InteriorChargeGap : Prop :=
  ∀ (κ Y : Type) [Fintype κ] (U : ℝ) (K : κ → Embed.Island Y U) (p d : ℕ),
  ∃ ν ε : ℝ, 0 < ν ∧ 0 < ε ∧
    ∀ {T X R : Type} [Fintype T] [Fintype X] [Fintype R]
      [Nonempty T] [DecidableEq T] [DecidableEq X]
      (τ : T → κ) (e : Embed.Tiles K τ ≃ X) (g : Net X R) (t : ℝ) (m : ℕ),
      Embed.Crossing (Embed.repeatAt K τ e).label g →
      Embed.Cap (Embed.repeatAt K τ e).label g d →
      (∀ r, |g.amp r| ≤ 1) → |t| ≤ ε → (Embed.repeatAt K τ e).margin m p →
      let B := (Embed.repeatAt K τ e).assemble g t
      ∃ hH : ∀ n k, (jointH B n k U).IsHermitian,
        let E := fun n k => sInf (Set.range (hH n k).eigenvalues)
        let D := fun n k => E n k - E m m - U/2*((n:ℝ)-k)
        (∀ n k, n ≤ Fintype.card X → k ≤ Fintype.card X →
          2*ν*|(n:ℝ)-k| - ν*(|(n:ℝ)-m| + |(k:ℝ)-m|) ≤ D n k) ∧
        (∀ n k, n ≤ Fintype.card X → k ≤ Fintype.card X →
          OneParticle m n k → ν ≤ D n k) ∧
        (∀ n k l r, n ≤ Fintype.card X → k ≤ Fintype.card X →
          l ≤ Fintype.card X → r ≤ Fintype.card X →
          OneParticle m n k → OneParticle m l r → k+1 = n → l+1 = r →
          2*ν ≤ E n k + E l r - 2*E m m)

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The insulating hopping pattern on the comparison box. -/
def dimerAt (a : ι) (p q : ℕ) (v : ℝ) (S : ι → ℕ) [∀ i, NeZero (S i)] (e : Edge S) :=
  pattern a p q 2 v (fun i => ((e.1 i).val : ZMod (period a q i)),e.2)

def physicalRange (a : ι) (q k : ℕ) := (k+2) * ∑ i, period a q i

def Dark (a : ι) (p q : ℕ) (U v : ℝ) (l : ℕ)
    (S : ι → ℕ) [∀ i, NeZero (S i)] (m : ℕ) :=
  let w := dimerAt a p q v S
  TwoValues w 2 v ∧ Dispersive w ∧
  (∀ β : ℝ, 0 ≤ β → ∀ x y : Point S, ∀ k, physicalRange a q k ≤ distance x y →
    ‖G (grid w) m U β 0 x y‖ ≤ 512 / 2^k) ∧
  (∀ β : ℝ, 0 < β → ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
    |stiffness w m U β r s| ≤ (3/4:ℝ)^l)

def OrderedBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ) (U v B b c : ℝ)
    (l m : ℕ) [NeZero l] :=
  ∀ β : ℝ, 0 < β → β*v^2/U ∈ Set.Icc b (B*b) →
    ∀ x y : Box P (fun _ => l), x ≠ y →
      c ≤ (G (grid (repeatCell P (fun _ => l) w)) m U β 0 x y).re

def StiffBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ) (U v B b j : ℝ)
    (l m : ℕ) [NeZero l] :=
  ∀ β : ℝ, 0 < β → β*v^2/U ∈ Set.Icc b (B*b) →
    ∀ ρ : ι → ℝ, j * (∑ i, (ρ i)^2) ≤
      stiffness (repeatCell P (fun _ => l) w) m U β ρ (-ρ)

def BrightBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ) (U v B b c j : ℝ)
    (l m : ℕ) [NeZero l] :=
  StiffBox P w U v B b j l m ∧ (Fintype.card ι = 3 → OrderedBox P w U v B b c l m)

def ModeFloor {X : Type} [Fintype X] (C : X → X → ℂ) (c : ℝ) :=
  c * (Fintype.card X:ℝ)^2 ≤ ∑ x, ∑ y, (C x y).re ∧
    ∃ (μ : ℝ) (u : X → ℂ), u ≠ 0 ∧ Matrix.of C *ᵥ u = (μ:ℂ) • u ∧
      c * Fintype.card X ≤ μ

def ModeBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v B b c g : ℝ) (l m : ℕ) [NeZero l] :=
  ∀ β : ℝ, 0 < β → β*v^2/U ∈ Set.Icc b (B*b) →
    let C := G (grid (repeatCell P (fun _ => l) w)) m U β 0
    (Fintype.card ι = 3 → ModeFloor C (c/2)) ∧
    (Fintype.card ι = 2 → ModeFloor C
      (g / (2*(Fintype.card (Point P):ℝ)^2 * (1+2*(l:ℝ))^(1/100000000:ℝ))))

def PlanarBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v B b k α η g : ℝ) (l m : ℕ) [NeZero l] :=
  ∀ β : ℝ, 0 < β → β*v^2/U ∈ Set.Icc b (B*b) →
    let N := fun _ : ι => l
    let C := G (grid (repeatCell P N w)) m U β 0
    (∀ x y : Box P N, x ≠ y →
      k / (1 + (distance x y:ℝ))^η ≤ (C x y).re ∧
      ‖C x y‖ ≤ (1 + (distance x y:ℝ))^(-α)) ∧
    ∀ o t : Point N, o ≠ t → ∃ x y : Box P N, cell P N x = o ∧ cell P N y = t ∧
      g / (1 + (distance o t:ℝ))^(1/100000000:ℝ) ≤ (C x y).re

def PhaseBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v B b c j k α η g : ℝ) (l m : ℕ) [NeZero l] :=
  BrightBox P w U v B b c j l m ∧
    (Fintype.card ι = 2 → PlanarBox P w U v B b k α η g l m) ∧
      ModeBox P w U v B b c g l m

def PhaseWindow (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v ω δ B b c j k α η g : ℝ) :=
  ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l], Even l →
    let V := Fintype.card (Box P (fun _ => l))
    ∀ m ≤ V, |2*(m:ℝ)-V| ∈ Set.Icc (δ*V) ((1-2*ω)*V) →
      PhaseBox P w U v B b c j k α η g l m

def CommonPhases (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (a : ι) (p q : ℕ) [NeZero q] (U v B b c j k α η g : ℝ) :=
  ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l],
    let S := fun i => P i * (2*q*l)
    let V := Fintype.card (Point S)
    ∃ m, m*q = V*p ∧ 0 < m ∧ m < V ∧ Dark a p q U v l S m ∧
      PhaseBox P w U v B b c j k α η g (2*q*l) m

end Torus

/-- One temperature and filling window and two patterns compared on identical physical boxes. -/
def BilayerPhases : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 3 →
  ∀ ω δ B : ℝ, 0 < ω → ω ≤ 1/2 → 0 < δ → 1 < B →
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι), Fintype.card ι = n ∧
  ∃ (a : ι) (P : ι → ℕ) (_ : ∀ i, NeZero (P i)) (b Δ : ℝ), 1 ≤ b ∧ 0 < Δ ∧
    Δ ≤ Cold.scale ∧ ∀ U : ℝ, 0 < U → U ≤ Δ →
    ∃ u : ℝ, 0 < u ∧ u ≤ insulatorCutoff q ∧ ∀ v : ℝ, 0 < v → v ≤ u →
    ∃ (w : Edge P → ℝ) (c j k α η g : ℝ), TwoValues w 2 v ∧ Dispersive w ∧ 0 < c ∧ 0 < j ∧
      0 < k ∧ 0 < α ∧ 0 < η ∧ 0 < g ∧
      PhaseWindow P w U v ω δ B b c j k α η g ∧
      CommonPhases P w a p q U v B b c j k α η g

end Exciton
