module

public import Exciton.KnotInduction

/-! Uniform lower bounds, nonvanishing, and deletion ratios for every finite subset. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

namespace Local
variable (h : Local G W D ε)
include h

theorem one_step (hi : i ∉ S) :
    (1-ε*2^D)*‖sumAt W S‖ ≤ ‖sumAt W (insert i S)‖ ∧
    ‖sumAt W (insert i S)‖ ≤ (1+ε*2^D)*‖sumAt W S‖ := by
  have hh := h.step_small (h.control S) hi
  constructor
  · rw [norm_sub_rev] at hh
    linarith [norm_le_norm_sub_add (sumAt W S) (sumAt W (insert i S))]
  linarith [norm_le_norm_sub_add (sumAt W (insert i S)) (sumAt W S)]

theorem sandwich (S : Finset I) :
    (1-ε*2^D)^S.card ≤ ‖sumAt W S‖ ∧ ‖sumAt W S‖ ≤ (1+ε*2^D)^S.card := by
  induction S using Finset.induction_on with
  | empty => simp [sumAt,subtotal,h.empty]
  | @insert i S hi ih =>
    have hp := h.nonneg
    rw [card_insert_of_notMem hi,pow_succ',pow_succ']
    exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by linarith [h.small])).trans (h.one_step hi).1,
      (h.one_step hi).2.trans (mul_le_mul_of_nonneg_left ih.2 (by positivity))⟩

theorem never (S : Finset I) : sumAt W S ≠ 0 :=
  norm_pos_iff.mp ((pow_pos (by linarith [h.small]) S.card).trans_le (h.sandwich S).1)

theorem quotient (hi : i ∉ S) : ‖sumAt W (insert i S)/sumAt W S - 1‖ ≤ ε*2^D := by
  rw [div_sub_one (h.never S),norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.never S))]
  exact h.step_small (h.control S) hi

theorem sensitivity {W' : Finset I → ℂ} (h' : Local G W' D ε)
    (hi : i ∉ S) (hc : ∀ T ⊆ S, W T = W' T) :
    ‖sumAt W' (insert i S)/sumAt W (insert i S) - 1‖ ≤ 3*(ε*2^D) := by
  have he : sumAt W S = sumAt W' S := by
    simp only [sumAt,subtotal,empty_union]
    exact sum_congr rfl fun T ht => hc T (mem_powerset.mp ht)
  rw [div_sub_one (h.never _),norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.never _))]
  have hp : 0 ≤ ε*2^D := by have := h.nonneg; positivity
  have hh := h'.step_small (h'.control S) hi
  rw [← he] at hh
  have ht := h.step_small (h.control S) hi
  rw [norm_sub_rev] at ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sumAt W S) _).trans ((add_le_add hh ht).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (h.step_lower (h.control S) hi) hp,
    mul_nonneg hp (norm_nonneg (sumAt W S))]

end Local

end Knots

end Exciton
