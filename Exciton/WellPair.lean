module

public import Exciton.WellPivot

/-! One local inverse suffices inside the total unperturbed Hamiltonian. -/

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


theorem common (h : Well A P γ) (ha : Commute A C) (hb : Commute B (C-A))
    (hv : P*B*P = 0) : linearTerm (h.pivot B) C B = (1-P)*B*(1-P) := by
  have hm := h.pivot_commutes (ha.sub_right (Commute.refl _)) hb
  have he : bracket (h.pivot B) (C-A) = 0 := sub_eq_zero.mpr hm.eq
  rw [map_sub,sub_eq_zero] at he
  rw [← h.pivot_weak hv,linearTerm,linearTerm,he]

theorem annihilated (h : Well A P γ) : P * green h.adj = 0 := by
  simpa only [conjTranspose_mul,h.cut.adj.eq,(green_hermitian _).eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose h.annihilates

theorem pivot_right (h : Well A P γ) (B : Mat I) : h.pivot B * P = green h.adj * B * P := by
  rw [pivot,Matrix.sub_mul,Matrix.mul_assoc,h.cut.square,Matrix.mul_assoc _ (green _),
    h.annihilates,Matrix.mul_zero,sub_zero]

theorem pivot_left (h : Well A P γ) (B : Mat I) : P * h.pivot B = -(P * B * green h.adj) := by
  rw [pivot,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,h.annihilated,Matrix.zero_mul,
    Matrix.zero_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,h.cut.square,zero_sub]

theorem paired (h : Well A P γ) (B : Mat I) :
    P*((1/2:ℝ) • (bracket (h.pivot B) B + bracket (h.pivot B) ((1-P)*B*(1-P))))*P =
      -(P*B*green h.adj*B*P) := by
  have hl : P*((1-P)*B*(1-P)) = 0 := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.cut.zero,Matrix.zero_mul,Matrix.zero_mul]
  have hr : (1-P)*B*(1-P)*P = 0 := by rw [Matrix.mul_assoc,h.cut.zero',Matrix.mul_zero]
  have he (M : Mat I) : P*bracket (h.pivot B) M*P =
      (P*h.pivot B)*(M*P)-(P*M)*(h.pivot B*P) := by
    change P*(h.pivot B*M-M*h.pivot B)*P = _
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,he,he,hl,hr,
    h.pivot_left,h.pivot_right]
  simp only [Matrix.mul_zero,Matrix.zero_mul,Matrix.neg_mul,Matrix.mul_assoc]
  module

end Well


end Circuit

end Exciton
