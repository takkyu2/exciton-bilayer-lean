module

public import Mathlib

/-!
Two layers of spinless electrons. The occupation strings start from an empty
first layer and a filled second layer. A true bit labels the second layer.
Every site in the second string therefore denotes a hole. The two factors
are ordered consecutively. No on-site states are removed.
-/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
section

abbrev Mat (ι : Type) := Matrix ι ι ℂ
abbrev Fock (X : Type) := Finset X × Finset X
abbrev Fixed (X : Type) (m : ℕ) := {s : Finset X // s.card = m}
abbrev Sector (X : Type) (m : ℕ) := Fixed X m × Fixed X m

/-- An edge has one specified orientation. Its reverse is included by adjunction. -/
structure Net (X E : Type) where
  dst : E → X
  src : E → X
  amp : E → ℝ

variable {X E : Type} [Fintype X] [DecidableEq X]

def flipAt (x : X) (s : Finset X) := if x ∈ s then s.erase x else insert x s
def jw (x : X) (s : Finset X) : ℂ :=
  (-1) ^ (s.filter fun y => Fintype.equivFin X y < Fintype.equivFin X x).card

/-- In a single factor, true creates an excitation relative to the reference. -/
def bit (x : X) (p : Bool) : Mat (Finset X) := Matrix.of fun s r =>
  if decide (x ∈ s) = p ∧ r = flipAt x s then jw x s else 0

def parity (X : Type) [Fintype X] [DecidableEq X] : Mat (Finset X) :=
  diagonal fun s => (-1) ^ s.card

def create (x : X) (b : Bool) : Mat (Fock X) :=
  if b then parity X ⊗ₖ bit x false else bit x true ⊗ₖ 1
def destroy (x : X) (b : Bool) := (create x b)ᴴ
def hop (x y : X) (b : Bool) := create x b * destroy y b
def exciton (x : X) := create x false * destroy x true

def embed (m : ℕ) (s : Sector X m) : Fock X := (s.1.val, s.2.val)
def block (m : ℕ) (A : Mat (Fock X)) := A.submatrix (embed m) (embed m)

def weight (t a : ℝ) : ℂ := t * Complex.exp (a * Complex.I)

variable [Fintype E]

def forward (g : Net X E) (A : E → ℝ) (b : Bool) : Mat (Fock X) :=
  ∑ e, weight (g.amp e) (A e) • hop (g.dst e) (g.src e) b

def full (g : Net X E) (U : ℝ) (A B : E → ℝ) : Mat (Fock X) :=
  -(forward g A false + (forward g A false)ᴴ) +
    (forward g B true + (forward g B true)ᴴ) +
    U • (∑ x : X, hop x x false * hop x x true)

def H (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :=
  block m (full g U A B)
def heat (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :=
  NormedSpace.exp ((-β) • H g m U A B)
def Z (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  (heat g m U β A B).trace.re
def G (g : Net X E) (m : ℕ) (U β : ℝ) (A : E → ℝ) (x y : X) : ℂ :=
  (heat g m U β A A * block m (exciton x * (exciton y)ᴴ)).trace /
    (Z g m U β A A : ℂ)

def free (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  -Real.log (Z g m U β A B) / β

/-- The unnormalised finite-volume curvature along a line of seam angles. -/
def curvature (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) : ℝ :=
  deriv (deriv fun s : ℝ => free g m U β (s • A) (s • B)) 0

section
def Proper (g : Net X E) := ∀ e, g.dst e ≠ g.src e
end

namespace Plane
variable {L : ℕ} [NeZero L]
def rad (z : ZMod L) := min z.val (L-z.val)
end Plane

namespace Torus
variable {ι : Type} [DecidableEq ι]
abbrev Point (S : ι → ℕ) := ∀ i, ZMod (S i)
abbrev Edge (S : ι → ℕ) := Point S × ι
def unit (S : ι → ℕ) (i : ι) : Point S := Pi.single i 1
def tip {S : ι → ℕ} (e : Edge S) : Point S := e.1 + unit S e.2
def grid {S : ι → ℕ} (w : Edge S → ℝ) : Net (Point S) (Edge S) := ⟨tip,Prod.fst,w⟩
abbrev Box (P N : ι → ℕ) := Point (fun i => P i * N i)
abbrev Bond (P N : ι → ℕ) := Edge (fun i => P i * N i)
variable [Fintype ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
def cell (P N : ι → ℕ) (x : Box P N) : Point N := fun i => ↑((x i).val / P i)
def within (P N : ι → ℕ) (x : Box P N) : Point P := fun i => ↑(x i).val
variable {S : ι → ℕ} [∀ i, NeZero (S i)]
def distance (x y : Point N) := ∑ i, Plane.rad (y i - x i)
def repeatCell (P N : ι → ℕ) (A : Edge P → ℝ) (e : Bond P N) :=
  A (within P N e.1,e.2)
def TwoValues {E : Type} (w : E → ℝ) (t h : ℝ) :=
  0 < h ∧ h < t ∧ Set.range w = {t,h}
def seam (S : ι → ℕ) (r : ι → ℝ) (e : Edge S) :=
  if (e.1 e.2).val + 1 = S e.2 then r e.2 else 0
def angle (S : ι → ℕ) (r : ι → ℝ) (i : ι) := (S i:ℝ) * r i
def stiffness (w : Edge S → ℝ) (m : ℕ) (U β : ℝ) (r s : ι → ℝ) :=
  curvature (grid w) m U β (seam S (angle S r)) (seam S (angle S s)) /
    (Fintype.card (Point S) : ℝ)
def translation (w : Edge P → ℝ) (i : ι) : Mat (Point P) :=
  Matrix.of fun x y => if x = tip (y,i) then (w (y,i):ℂ) else 0
def bloch (w : Edge P → ℝ) (p : ι → ℂ) :=
  ∑ i, (p i • translation w i + conj (p i) • (translation w i)ᴴ)

namespace Plateau
def period (a : ι) (q : ℕ) (i : ι) := if i = a then 2*q else 1
instance period_ne (a : ι) (q : ℕ) [NeZero q] (i : ι) : NeZero (period a q i) := by
  unfold period
  split <;> infer_instance
def count (p q : ℕ) := 2 * min p (q-p)
def strong (a : ι) (p q : ℕ) (e : Edge (period a q)) : Prop :=
  e.2 = a ∧ (e.1 a).val < 2 * count p q ∧ (e.1 a).val % 2 = 0
open Classical in
def pattern (a : ι) (p q : ℕ) (t h : ℝ) (e : Edge (period a q)) : ℝ :=
  if strong a p q e then t else h
def filling (p : ℕ) (N : ι → ℕ) := 2*p * ∏ i, N i
end Plateau
end Torus

namespace Cold
def joint (n r : ℕ) (i : Fixed X n × Fixed X r) : Fock X :=
  (i.1.val,i.2.val)
def jointH (g : Net X E) (n r : ℕ) (U : ℝ) :=
  (full g U 0 0).submatrix (joint n r) (joint n r)
def penalty (m n r : ℕ) (μ : ℝ) :=
  μ * (((n:ℝ)-m)+(r-m)) + 98/100 * (|((n:ℝ)-m)| + |(r:ℝ)-m|)
def OneParticle (m n r : ℕ) :=
  (n = m ∧ (r = m+1 ∨ m = r+1)) ∨ (r = m ∧ (n = m+1 ∨ m = n+1))
def edgeField (p q : ℕ) : ℝ := if 2*p < q then -1 else 1
def scale : ℝ := 1/10000000000
def threshold (q : ℕ) : ℝ := 1000000000 * q
end Cold

namespace Spread
def nextTo (g : Net X E) (x v : X) :=
  ∃ e, (g.src e = x ∧ g.dst e = v) ∨ (g.dst e = x ∧ g.src e = v)
inductive Walk (g : Net X E) : ℕ → X → X → Prop
  | stay (k : ℕ) (x : X) : Walk g k x x
  | step {k : ℕ} {x z u : X} : nextTo g x z → Walk g k z u → Walk g (k+1) x u
end Spread

namespace Magnet
def Linked (g : Net X E) := ∀ x y : X, ∃ k, Spread.Walk g k x y
structure Connected (g : Net X E) (U : ℝ) : Prop where
  proper : Proper g
  positive : ∀ i, 0 < g.amp i
  linked : Linked g
  repels : 0 < U
def color (L : Finset X) (x : X) : ℂ := if x ∈ L then 1 else -1
def Alternating (g : Net X E) (L : Finset X) :=
  ∀ i, color L (g.dst i) = -color L (g.src i)
end Magnet

namespace Embed
open Magnet
structure Island (Z : Type) (U : ℝ) where
  X : Type
  E : Type
  [nodes : Fintype X]
  [edges : Fintype E]
  [eq : DecidableEq X]
  p : X → Z
  injective : Function.Injective p
  f : Net X E
  left : Finset X
  positive : Connected f U
  two : Alternating f left
  major : leftᶜ.card ≤ left.card
attribute [instance] Island.nodes Island.edges Island.eq
structure Layout (T Z : Type) (U : ℝ) where
  piece : T → Island Z U
  label : Z → T
  range : ∀ a z, z ∈ Set.range (piece a).p ↔ label z = a

variable {T Z R : Type} [Fintype T] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq Z] {U : ℝ}
def endpointSet (π : Z → T) (g : Net Z R) (r : R) : Finset T :=
  {π (g.dst r),π (g.src r)}
def Crossing (π : Z → T) (g : Net Z R) := ∀ r, π (g.dst r) ≠ π (g.src r)
def ports (π : Z → T) (g : Net Z R) (a : T) :=
  univ.filter fun r => a ∈ endpointSet π g r
def Cap (π : Z → T) (g : Net Z R) (d : ℕ) := ∀ a, (ports π g a).card ≤ d
namespace Layout
variable (D : Layout T Z U)
abbrev Strong := Σ a, (D.piece a).E
abbrev Edges (R : Type) := D.Strong ⊕ R
def dense : Net Z D.Strong where
  dst i := (D.piece i.1).p ((D.piece i.1).f.dst i.2)
  src i := (D.piece i.1).p ((D.piece i.1).f.src i.2)
  amp i := (D.piece i.1).f.amp i.2
def assemble (g : Net Z R) (t : ℝ) : Net Z (D.Edges R) where
  dst := Sum.elim D.dense.dst g.dst
  src := Sum.elim D.dense.src g.src
  amp := Sum.elim D.dense.amp (fun r => t * g.amp r)
def first := ∑ a, (D.piece a).leftᶜ.card
def last := ∑ a, (D.piece a).left.card
def margin (m p : ℕ) := Fintype.card T ≤ p * (m - D.first) ∧
  Fintype.card T ≤ p * (D.last - m)
end Layout

variable {κ Y : Type} [Fintype κ] (K : κ → Island Y U)
abbrev Tiles (τ : T → κ) := Σ a, (K (τ a)).X
def repeatAt (τ : T → κ) (e : Tiles K τ ≃ Z) : Layout T Z U where
  piece a :=
    { (K (τ a)) with
      p := fun x => e ⟨a,x⟩
      injective := by
        intro x y he
        simpa using e.injective he }
  label z := (e.symm z).1
  range a z := by
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective z
    rw [e.symm_apply_apply]
    constructor
    · rintro ⟨u,hu⟩
      exact congrArg Sigma.fst (e.injective hu).symm
    intro he
    change i = a at he
    subst i
    exact ⟨x,rfl⟩
end Embed
end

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

theorem bilayer_phases : BilayerPhases := by sorry
theorem canonical_response : CanonicalResponse := by sorry
theorem plane_bounds : PlaneBounds := by sorry
theorem fixed_distance : LocalFloor := by sorry
theorem no_flat_bands : TwoBandSigns := by sorry
theorem all_temperatures : AllTemperatures := by sorry
theorem insulating_ground : InsulatingGround := by sorry
theorem plateau_energies : PlateauEnergies := by sorry
theorem ground_multiplet : GroundMultiplet := by sorry
theorem interior_charge : InteriorChargeGap := by sorry

end Exciton
