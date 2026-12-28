module

public import Exciton.KnotStable

/-! Changing a bounded number of local data in a nonvanishing finite polymer sum. -/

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

open Filter Topology
variable [Fintype I] {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

namespace Local
variable (h : Local G W D ε) {W' : Finset I → ℂ} (h' : Local G W' D ε)
include h h'
omit [Fintype I] in
theorem several (ha : ε*2^D ≤ 1/64) (hn : J.card ≤ 10)
    (hd : Disjoint J S) (hc : ∀ T ⊆ S, W T = W' T) :
    ‖sumAt W' (J ∪ S) - sumAt W (J ∪ S)‖ ≤
      4*J.card*(ε*2^D)*‖sumAt W (J ∪ S)‖ := by
  have hp : 0 ≤ ε*2^D := by have := h.nonneg; positivity
  induction J using Finset.induction_on with
  | empty =>
    have he : sumAt W S = sumAt W' S := by
      simp only [sumAt,subtotal,empty_union]
      exact sum_congr rfl fun T ht => hc T (mem_powerset.mp ht)
    simp [he]
  | @insert i J hi ih =>
    obtain ⟨hs,hd⟩ := disjoint_insert_left.mp hd
    rw [card_insert_of_notMem hi] at hn
    have hx : i ∉ J ∪ S := by simp [hi,hs]
    have hy := ih (by omega) hd
    have h₁ := h.step_small (h.control (J ∪ S)) hx
    have h₂ := h'.step_small (h'.control (J ∪ S)) hx
    have hb : 4*(J.card:ℝ)*(ε*2^D) ≤ 1 := by
      have hj : (J.card:ℝ) ≤ 9 := by exact_mod_cast (show J.card ≤ 9 by omega)
      nlinarith
    have ht : ‖sumAt W' (J ∪ S)‖ ≤ 2 * ‖sumAt W (J ∪ S)‖ := by
      linarith [norm_le_norm_sub_add (sumAt W' (J ∪ S)) (sumAt W (J ∪ S)),
        mul_le_mul_of_nonneg_right hb (norm_nonneg (sumAt W (J ∪ S)))]
    have hq : 4*((J.card:ℝ)+1)*(ε*2^D) ≤ 1 := by
      have hj : (J.card:ℝ)+1 ≤ 10 := by exact_mod_cast hn
      nlinarith
    rw [insert_union,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hl := (h.one_step hx).1
    apply (norm_sub_le_norm_sub_add_norm_sub _ (sumAt W' (J ∪ S)) _).trans
    rw [norm_sub_rev (sumAt W' (J ∪ S))]
    apply (add_le_add h₂ (norm_sub_le_norm_sub_add_norm_sub _ (sumAt W (J ∪ S)) _)).trans
    rw [norm_sub_rev (sumAt W (J ∪ S))]
    linarith [mul_le_mul_of_nonneg_left ht hp,
      mul_le_mul_of_nonneg_right hq (mul_nonneg hp (norm_nonneg (sumAt W (J ∪ S)))),
      mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*((J.card:ℝ)+1)*(ε*2^D) by positivity)]

end Local

theorem Stable.change_few (h : Stable G Y D ε z) (h' : Stable G Y' D ε w)
    (ha : ε*2^D ≤ 1/64) (hn : J.card ≤ 9)
    (hc : ∀ n S, Disjoint J S → Y n S = Y' n S) :
    ‖w/z-1‖ ≤ 36*(ε*2^D) := by
  refine le_of_tendsto (((h'.lim.div h.lim h.live).sub_const 1).norm) ?_
  filter_upwards [h.loc,h'.loc] with n hl hl'
  change ‖sumAt (Y' n) univ / sumAt (Y n) univ - 1‖ ≤ _
  rw [div_sub_one (hl.never _),norm_div,div_le_iff₀ (norm_pos_iff.mpr (hl.never _))]
  have hh := hl.several hl' ha (hn.trans (by decide : 9 ≤ 10))
    disjoint_compl_right (fun T ht => hc n T (disjoint_compl_right.mono_right ht))
  rw [union_compl] at hh
  have hp := hl.nonneg
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 4*(J.card:ℝ) ≤ 36 by exact_mod_cast (show 4*J.card ≤ 36 by omega))
    (by positivity)) (norm_nonneg _))

end Knots

end Exciton
