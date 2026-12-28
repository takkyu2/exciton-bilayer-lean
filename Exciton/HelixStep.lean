module

public import Exciton.HelixCost

/-! Separate the upper and lower portions of the second variation on opposite sides of a step. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

omit [Fintype I] [DecidableEq I] in
theorem split_cost (_hc : 0 ≤ d)
    (hs : ∀ i, (a i = d ∧ c ≤ v i) ∨ (a i = 0 ∧ v i ≤ c)) (i j : I) :
    |a i| * |min (v j-c) 0| + |max (v i-c) 0| * |a j + -d| ≤
      |a i - a j| * |v i - v j| := by
  rcases hs i with ⟨hi,hi'⟩ | ⟨hi,hi'⟩ <;> rcases hs j with ⟨hj,hj'⟩ | ⟨hj,hj'⟩
  · simp [hi,hj,min_eq_right (sub_nonneg.mpr hj')]
  · rw [hi,hj,min_eq_left (sub_nonpos.mpr hj'),max_eq_left (sub_nonneg.mpr hi'),
      abs_of_nonpos (sub_nonpos.mpr hj'),abs_of_nonneg (sub_nonneg.mpr hi'),
      abs_of_nonneg (sub_nonneg.mpr (hj'.trans hi')),zero_add,abs_neg,sub_zero]
    exact le_of_eq (by ring)
  · rw [hi,max_eq_right (sub_nonpos.mpr hi'),abs_zero,zero_mul,zero_mul,zero_add]
    positivity
  simp [hi,hj,max_eq_right (sub_nonpos.mpr hi')]

theorem FlatBound.step_cost (h : FlatBound F K) (hr : Rigid F) (hn : ∀ i j, 0 ≤ K i j)
    (he : ∀ i j, K i j = K j i) (hc : 0 ≤ d)
    (hs : ∀ i, (a i = d ∧ c ≤ v i) ∨ (a i = 0 ∧ v i ≤ c)) (x : I → ℝ) :
    |bend F x a v| ≤ strain K a v := by
  let u : I → ℝ := fun i => min (v i-c) 0
  let w : I → ℝ := fun i => max (v i-c) 0
  have hv : v + (fun _ => -c) = u+w := by
    ext i
    simp only [u,w,Pi.add_apply,min_add_max,add_zero,sub_eq_add_neg]
  have hl : |bend F x a u| ≤ price K a u := h.bilinear x a u
  have hk : |bend F (x+u) a w| ≤ price K w (a+fun _ => -d) := by
    rw [← hr.bend_const _ _ _ (-d),price_swap he]
    exact h.bilinear _ _ _
  rw [← hr.bend_const' _ _ _ (-c),hv,bend_add]
  apply (abs_add_le ..).trans
  refine (add_le_add hl hk).trans ?_
  simp only [price,strain,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simpa only [mul_add,← mul_assoc,u,w,Pi.add_apply] using
    mul_le_mul_of_nonneg_left (split_cost hc hs i j) (hn i j)

end Knots

end Exciton
