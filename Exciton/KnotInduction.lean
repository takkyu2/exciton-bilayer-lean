module

public import Exciton.KnotBase

/-! Deletion induction with a charge only on neighbors of the prescribed set. -/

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

theorem step_small (hs : bound G W ε S) (hi : i ∉ S) :
    ‖sumAt W (insert i S) - sumAt W S‖ ≤ (ε*2^D) * ‖sumAt W S‖ := by
  rw [sumAt,subtotal_insert W hi,insert_empty,sumAt,add_sub_cancel_left]
  exact (hs {i} (by simp [hi])).trans
    (mul_le_mul_of_nonneg_right (h.singleton i S) (norm_nonneg _))

theorem step_lower (hs : bound G W ε S) (hi : i ∉ S) :
    3/4 * ‖sumAt W S‖ ≤ ‖sumAt W (insert i S)‖ := by
  have he := (h.step_small hs hi).trans (mul_le_mul_of_nonneg_right h.small (norm_nonneg _))
  rw [norm_sub_rev] at he
  linarith [norm_le_norm_sub_add (sumAt W S) (sumAt W (insert i S))]

theorem isolated (hd : Disjoint J S) (ha : Disjoint (nearby G J) S) :
    ‖subtotal W J S‖ ≤ bill G ε J S * ‖sumAt W S‖ := by
  have he : subtotal W J S = W J * sumAt W S := by
    rw [sumAt,subtotal,subtotal,mul_sum]
    refine sum_congr rfl fun T ht => ?_
    rw [empty_union]
    exact h.split (hd.mono_right (mem_powerset.mp ht)) (ha.mono_right (mem_powerset.mp ht))
  have hh : rim G J S = ∅ := disjoint_iff_inter_eq_empty.mp ha.symm
  rw [he,norm_mul,bill,hh,card_empty,pow_zero,mul_one]
  exact mul_le_mul_of_nonneg_right (h.size J) (norm_nonneg _)

theorem next (hs : bound G W ε S) (hi : i ∉ S) (hn : i ∈ nearby G J)
    (hd : Disjoint J (insert i S)) :
    ‖subtotal W J (insert i S)‖ ≤ bill G ε J (insert i S) * ‖sumAt W (insert i S)‖ := by
  obtain ⟨hij,hjs⟩ := disjoint_insert_right.mp hd
  have he : bill G ε J (insert i S) = bill G ε J S * 2 := by
    rw [bill,rim_insert hn,card_insert_of_notMem (show i ∉ rim G J S from
      fun h => hi (mem_inter.mp h).1),pow_succ,bill,mul_assoc]
  have hn' : 0 ≤ bill G ε J S := by have := h.nonneg; unfold bill; positivity
  rw [subtotal_insert W hi,he]
  refine (norm_add_le ..).trans ((add_le_add (hs J hjs)
    ((hs (insert i J) (disjoint_insert_left.mpr ⟨hi,hjs⟩)).trans
      (mul_le_mul_of_nonneg_right (h.grow hij S) (norm_nonneg _)))).trans ?_)
  have hh := mul_le_mul_of_nonneg_left (h.step_lower hs hi) hn'
  nlinarith [mul_nonneg hn' (norm_nonneg (sumAt W S))]

theorem control (S : Finset I) : bound G W ε S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro J hd
    by_cases hh : Disjoint (nearby G J) S
    · exact h.isolated hd hh
    obtain ⟨i,hi,hiS⟩ := not_disjoint_iff.mp hh
    have ht := h.next (ih _ (erase_ssubset hiS)) (notMem_erase i S) hi
    rw [insert_erase hiS] at ht
    exact ht hd

end Local

end Knots

end Exciton
