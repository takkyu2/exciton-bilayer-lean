module

public import Exciton.CrestField

/-! Total curvature cost of all the nonconstant layers. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η M : ℝ} {A : Edge N → ℝ}

namespace FullRound
variable (h : FullRound G c)
include h

theorem total_cost (hc : 0 ≤ c) (hξ : |ξ| ≤ 1/4) (hu : |u| ≤ 1) (A : Edge N → ℝ) :
    let H := fun x => ∑ i, ∑ k ∈ range (last N+1), portion G x i k A
    |H (ξ+u) + H (ξ-u) - 2*H ξ| ≤ Fintype.card (Point N) * (128*c*u^2*2) := by
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_control N _ _ (by positivity) ?_
  intro i k
  exact ((h i k).bend hξ hu (chart i k A)).trans_eq (by ring)

theorem well (hc : 0 ≤ c) (ht : c ≤ 640/1000000)
    (h₀ : ∀ x v : ℝ, |x| ≤ 1/4 → |v| ≤ 1 →
      (Fintype.card (Point N):ℝ)*(7/16)*v^2 ≤
        G (↑(x+v)) 0 + G (↑(x-v)) 0 - 2*G x 0)
    (hξ : |ξ| ≤ 1/4) (hu : |u| ≤ 1) (A : Edge N → ℝ) :
    (Fintype.card (Point N):ℝ)/4*u^2 ≤
      spread G (ξ+u) A + spread G (ξ-u) A - 2*spread G ξ A := by
  have hh := (abs_le.mp (h.total_cost hc hξ hu A)).1
  have hs := mul_le_mul_of_nonneg_right ht (show 0 ≤ (Fintype.card (Point N):ℝ)*u^2 by positivity)
  unfold spread
  linarith [h₀ ξ u hξ hu,show 0 ≤ (Fintype.card (Point N):ℝ)*u^2 by positivity]

end FullRound

end Trails

end Torus

end Exciton
