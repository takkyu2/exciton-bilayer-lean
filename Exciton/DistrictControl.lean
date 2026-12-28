module

public import Exciton.RowHeat

/-! A Schwarz criterion that only counts variables changed from their physical value. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {E : Type} [Fintype E] [DecidableEq E] {f : (E → ℂ) → ℂ} {N : ℝ}

theorem region_bound (ha : Along f) (hN : 0 ≤ N)
    (h : ∀ S : Finset E, ∀ z : E → ℂ, (∀ i, ‖z i‖ ≤ radius L) →
      (∀ i ∉ S, z i = 1) → ‖f z‖ ≤ N * Real.exp (S.card * cost L)) :
    Control (mixed (fun s => f (mask s))) univ N L := by
  intro I _ T _ hd
  let K := univ \ (I ∪ T)
  have hq : Disjoint I K := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₂).2 (mem_union_left _ h₁)
  have hs := subtotal_disk ha (radius_gt L) hd
    (M:=N * Real.exp ((I ∪ K).card * cost L)) (by
      intro z hz hx
      apply h
      · intro i
        by_cases hi : i ∈ I
        · exact hz i hi
        rw [hx i hi]
        exact mask_le _ _ _
      intro i hi
      obtain ⟨hI,hK⟩ := not_or.mp (mt mem_union.mpr hi)
      have ht : i ∈ T := by
        by_contra he
        exact hK (mem_sdiff.mpr ⟨mem_univ _,mt mem_union.mp (not_or.mpr ⟨hI,he⟩)⟩)
      simp [hx i hI,mask,ht])
  refine hs.trans ?_
  rw [card_union_of_disjoint hq,Nat.cast_add,add_mul,Real.exp_add,Real.exp_nat_mul,
    Real.exp_nat_mul]
  have hp : 0 < radius L := zero_lt_one.trans (radius_gt L)
  have he : miss L ≤ Real.exp 1 := by
    rw [miss,Real.exp_le_exp,cost]
    rw [div_le_iff₀ (by positivity)]
    simp
  have ht := (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2 / radius L)).trans
    (schwarz_factor L)
  have hm := miss_pos L
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ht I.card) (mul_nonneg hN (pow_nonneg hm.le _)))
  rw [mul_pow]
  change N * (miss L ^ I.card * miss L ^ K.card) * _ = N * miss L ^ K.card * _
  ring

end Cascade

end Exciton
