module

public import Exciton.ViewSpec

/-! Compare two fixed periodic patterns at the identical rational particle number and on the identical physical box. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

def SameBox (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (a : ι) (p q : ℕ) [NeZero q] (U v B c b : ℝ) (j : ℕ) :=
  ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l],
    let N := fun _ : ι => 2*q*l
    let S := fun i => P i * N i
    let V := Fintype.card (Point S)
    ∃ m, m*q = V*p ∧ 0 < m ∧ m < V ∧ Dark a p q U v l S m ∧
      ∀ β : ℝ, 0 < β → β*v^2/U ∈ Set.Icc b (B*b) →
        ∃ x y : Point S, physicalRange a q j ≤ distance x y ∧
          c ≤ (G (grid (repeatCell P N w)) m U β 0 x y).re

end Torus

open Torus

def MatchedPatterns : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 3 → ∀ ω : ℝ, 0 < ω → ω ≤ 1/2 →
  ∀ δ B : ℝ, 0 < δ → 1 < B →
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∃ c : ℝ, 0 < c ∧ ∀ (j : ℕ) (tol : ℝ), 0 < tol →
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι), Fintype.card ι = d ∧
  ∃ (a : ι) (P : ι → ℕ) (_ : ∀ i, NeZero (P i)) (w : Edge P → ℝ)
    (U v b : ℝ), 0 < U ∧ U ≤ Cold.scale ∧ 0 < v ∧ v ≤ insulatorCutoff q ∧
    1 ≤ b ∧ TwoValues w 2 v ∧ Dispersive w ∧
    AlignmentWindow P w U v ω δ B c tol b (physicalRange a q j) j ∧
    SameBox P w a p q U v B c b j

end Exciton
