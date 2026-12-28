module

public import Exciton.WellInverse

/-! Local generator from the inverse, with no ambient norm of the unperturbed Hamiltonian. -/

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


def pivot (h : Well A P γ) (B : Mat I) := green h.adj * B * P - P * B * green h.adj

theorem pivot_commutes (h : Well A P γ) (ha : Commute A C) (hb : Commute B C) :
    Commute (h.pivot B) C := by
  have hp := h.projection_commutes ha
  have hg : Commute (green h.adj) C := diagFun_commutes h.adj _ ha
  exact ((hg.mul_left hb).mul_left hp).sub_left ((hp.mul_left hb).mul_left hg)

theorem pivot_norm (h : Well A P γ) (hb : ‖B‖ ≤ b) : ‖h.pivot B‖ ≤ 2*b/γ := by
  have hb' := (norm_nonneg B).trans hb
  have hp := h.cut.norm_le
  have hg := h.inverse_norm
  calc
    _ ≤ ‖green h.adj * B * P‖ + ‖P * B * green h.adj‖ := norm_sub_le ..
    _ ≤ ‖green h.adj‖*‖B‖*‖P‖ + ‖P‖*‖B‖*‖green h.adj‖ := by
      apply add_le_add
      · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ (1/γ)*b*1+1*b*(1/γ) := by have := h.pos; gcongr
    _ = _ := by ring

theorem pivot_skew (h : Well A P γ) (hb : B.IsHermitian) : (h.pivot B)ᴴ = -h.pivot B := by
  simp only [pivot,conjTranspose_sub,conjTranspose_mul,h.cut.adj.eq,hb.eq,
    (green_hermitian _).eq,Matrix.mul_assoc,neg_sub]

theorem pivot_weak (h : Well A P γ) (hb : P*B*P = 0) :
    linearTerm (h.pivot B) A B = (1-P)*B*(1-P) := by
  change B+(h.pivot B*A-A*h.pivot B) = _
  rw [pivot,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc _ P A,h.start,Matrix.mul_zero,
    Matrix.mul_assoc _ (green _) A,h.inverse_left,← Matrix.mul_assoc A,
    ← Matrix.mul_assoc A,h.inverse_right,← Matrix.mul_assoc A,← Matrix.mul_assoc A,
    h.low,Matrix.zero_mul,Matrix.zero_mul]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hb]
  abel

end Well


end Circuit

end Exciton
