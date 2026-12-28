module

public import Exciton.LustreSpec
public import Exciton.Statements

/-! A public description of the physical block sums and their exact real angular representation. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

variable {n : ℕ}

def responseMass (w : Bond P N → ℝ) (m : ℕ) (U β : ℝ) (ρ : ι → ℝ) :=
  let S := fun i => P i * N i
  let A := seam S (angle S ρ)
  Z (grid w) m U β A (-A)

def blockSignal (w : Bond P N → ℝ) (m : ℕ) (U β κ : ℝ)
    (x : Point N → Fin n → Box P N) (σ : Fin n → ℝ) (o u : Point N) :=
  κ^2 * ∑ i, ∑ j, σ i * σ j * (G (grid w) m U β 0 (x o i) (x u j)).re

def Visible (w : Bond P N → ℝ) (m : ℕ) (U β κ c tol : ℝ) (R L₀ : ℕ)
    (K : ι → ℝ) (x : Point N → Fin n → Box P N) (σ : Fin n → ℝ) :=
  (∀ o u, o ≠ u → distance o u ≤ R →
    c * (n:ℝ)^2 ≤ ∑ i, ∑ j, (G (grid w) m U β 0 (x o i) (x u j)).re) ∧
  ∃ W : (ι → ℝ) → (Point N → ℝ) → ℝ,
    (∀ ρ, NearCosine P K ρ tol (W ρ) ∧ Mixture P K ρ tol (W ρ) ∧ ∀ L ≥ L₀,
      ∑ f, W ρ (gridAngle L f) = (L:ℝ)^Fintype.card (Point N) * responseMass w m U β ρ) ∧
    ∃ D : Point N → Point N → (Point N → ℝ) → ℝ, JointAngles P K 0 tol (W 0) D ∧
      ∀ o u : Point N, o ≠ u →
        (∀ θ, |D o u θ - Real.cos (θ o - θ u)| ≤ tol) ∧
        ∀ L ≥ L₀, angularMean L (W 0) (D o u) = blockSignal w m U β κ x σ o u

def AlignmentWindow (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v ω δ B c tol b : ℝ) (R n₀ : ℕ) :=
  ∃ n L₀ M₀ : ℕ, n₀ < n ∧ 0 < L₀ ∧ ∃ σ : Fin n → ℝ, (∀ i, |σ i| = 1) ∧
  ∀ a ∈ Set.Icc b (B*b), ∀ y ∈ Set.Icc δ (1-2*ω),
    ∃ (K : ι → ℝ) (κ : ℝ), (∀ i, 1/tol ≤ K i) ∧ (∀ i j, K i ≤ 40000000*K j) ∧
    0 < κ ∧ κ*n ≤ Real.sqrt (1/(2*c)) ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) → (∀ i, Even (P i*N i)) →
      M₀ ≤ Fintype.card (Point N) →
      ∃ x : Point N → Fin n → Box P N,
      (∀ o, Function.Injective (x o) ∧ ∀ j, cell P N (x o j) = o) ∧
      ∀ β : ℝ, 0 < β → β*v^2 = a*U →
      let V := Fintype.card (Box P N)
      ∀ m, m ≤ V → |2*(m:ℝ)-V| = y*V →
        Visible (repeatCell P N w) m U β κ c tol R L₀ K x σ

end Torus

end Exciton
