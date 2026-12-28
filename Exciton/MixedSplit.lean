module

public import Exciton.Mixed

/-! Pay trivially for the variables outside a sparse subfamily. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion

variable {E : Type} [DecidableEq E] {T J F : Finset E} {b : ℝ}

theorem mixed_union (hd : Disjoint T J) (f : Finset E → ℂ) :
    mixed f (T ∪ J) = mixed (fun U => mixed (fun I => f (U ∪ I)) J) T := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i T hi ih =>
    obtain ⟨hj,hd'⟩ := disjoint_insert_left.mp hd
    have he : i ∉ T ∪ J := by simp [hi,hj]
    rw [insert_union,mixed_insert _ he,mixed_insert _ hi,ih hd',ih hd' f]
    simp only [insert_union]

omit [DecidableEq E] in
theorem mixed_trivial (f : Finset E → ℂ) (h : ∀ U ⊆ F, ‖f U‖ ≤ b) :
    ‖mixed f F‖ ≤ 2^F.card * b := by
  refine (norm_sum_le ..).trans ((sum_le_sum (g:=fun _ => b) (fun U hu => ?_)).trans ?_)
  · exact (show ‖(-1:ℂ)^(F.card-U.card)*f U‖ ≤ b by
      simpa [norm_mul] using h U (mem_powerset.mp hu))
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]

theorem mixed_restrict (hj : J ⊆ F) (f : Finset E → ℂ)
    (h : ∀ B ⊆ F, Disjoint B J → ‖mixed (fun I => f (B ∪ (J \ I))) J‖ ≤ b) :
    ‖mixed (fun I => f (F \ I)) F‖ ≤ 2^F.card * b := by
  have hh : 0 ≤ b := (norm_nonneg _).trans (h ∅ (empty_subset _) (by simp))
  have he : Disjoint (F \ J) J := sdiff_disjoint
  have hd := mixed_union he (fun I => f (F \ I))
  rw [sdiff_union_of_subset hj] at hd
  rw [hd]
  refine (mixed_trivial _ ?_).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)) hh)
  intro U hu
  have hm : Disjoint ((F \ J) \ U) J := Disjoint.mono_left sdiff_subset he
  have heq (I : Finset E) (hi : I ⊆ J) : F \ (U ∪ I) = ((F \ J) \ U) ∪ (J \ I) := by
    ext i
    have h₁ : i ∈ I → i ∈ J := fun h => hi h
    have h₂ : i ∈ J → i ∈ F := fun h => hj h
    have h₃ : i ∈ U → i ∉ J := fun h => (mem_sdiff.mp (hu h)).2
    simp only [mem_sdiff,mem_union]
    tauto
  have hx := h _ (sdiff_subset.trans sdiff_subset) hm
  rwa [← mixed_congr (f:=fun I => f (F \ (U ∪ I))) (fun I hi => congrArg f (heq I hi))] at hx

end Expansion

end Exciton
