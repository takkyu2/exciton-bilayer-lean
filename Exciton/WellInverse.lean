module

public import Exciton.Well

/-! Local inverses, their commutants, and a bound independent of the ambient dimension. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
open scoped MatrixOrder

variable {γ : ℝ}

namespace Well


theorem inverse_right (h : Well A P γ) : A * green h.adj = 1-P := by
  have hu : A * (1-A*green h.adj) = 0 := by
    have hc : Commute (green h.adj) A := diagFun_commutes h.adj (·⁻¹) (Commute.refl A)
    rw [Matrix.mul_sub,Matrix.mul_one,← hc.eq,← Matrix.mul_assoc,← hc.eq,green_eq,sub_self]
  have he := h.kernel hu
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h.start,Matrix.zero_mul,sub_zero] at he
  have hs := congrArg (fun X : Mat I => 1-X) he
  rw [sub_sub_cancel] at hs
  exact hs.symm

theorem inverse_left (h : Well A P γ) : green h.adj * A = 1-P := by
  simpa only [conjTranspose_mul,h.adj.eq,(green_hermitian _).eq,h.cut.adj.eq,
    conjTranspose_sub,conjTranspose_one] using congrArg Matrix.conjTranspose h.inverse_right

theorem annihilates (h : Well A P γ) : green h.adj * P = 0 := by
  have he := green_full h.adj
  rw [Matrix.mul_assoc,h.inverse_right,Matrix.mul_sub,Matrix.mul_one] at he
  exact sub_eq_self.mp he

theorem projection_commutes (h : Well A P γ) (hc : Commute A B) : Commute P B := by
  have hh : Commute (green h.adj) B := diagFun_commutes h.adj _ hc
  have he := (Commute.one_left B).sub_left (hh.mul_left hc)
  rwa [h.inverse_left,sub_sub_cancel] at he

theorem inverse_norm (h : Well A P γ) : ‖green h.adj‖ ≤ 1/γ := by
  have ht := (Matrix.le_iff.mp h.gap).conjTranspose_mul_mul_same (green h.adj)
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    (green_hermitian _).eq,green_full,Matrix.mul_sub,Matrix.mul_one,h.annihilates,sub_zero] at ht
  have hx : 0 ≤ green h.adj * green h.adj := by
    simpa only [(green_hermitian _).eq] using
      (posSemidef_conjTranspose_mul_self (green h.adj)).nonneg
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr ht)
    (smul_nonneg h.pos.le hx)
  have hm := l2_opNorm_conjTranspose_mul_self (green h.adj)
  rw [(green_hermitian _).eq] at hm
  rw [norm_smul,Real.norm_of_nonneg h.pos.le,hm] at he
  rw [le_div_iff₀ h.pos]
  by_cases hz : ‖green h.adj‖ = 0
  · simp [hz]
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  nlinarith

end Well


end Circuit

end Exciton
