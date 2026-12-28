module

public import Exciton.CoupledFields

/-! Reordering a single spin component and a normalized phase step. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

theorem stair_cross (n : ℕ) (d e : Bool) :
    bracket (ladder n false d) (ladder n true e) = 0 := by
  cases d <;> cases e <;>
    simp only [bracket_def,ladder,rightUp,leftUp,Bool.false_eq_true,ite_true,ite_false,
      conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,
      Matrix.mul_one,sub_self]

theorem axis_cross (n : ℕ) (d : Bool) :
    bracket (axis n false) (ladder n true d) = 0 := by
  cases d <;> simp only [bracket_def,ladder,axis,rightZ,leftUp,Bool.false_eq_true,ite_true,
    ite_false,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,sub_self]

theorem ladder_bracket (n : ℕ) (i d : Bool) :
    bracket (ladder n i (!d)) (ladder n i d) = (-2*sign d) • axis n i := by
  have hl := ladder_square n i d
  have hr := ladder_square n i (!d)
  rw [ladder_adj] at hl
  rw [ladder_adj,Bool.not_not] at hr
  rw [bracket_def,hl,hr]
  cases d <;> simp only [sign,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ite_true,ite_false] <;> module

theorem toward_ladder (n : ℕ) (i d e : Bool) :
    ‖bracket (ladder n i d) (ladder n true e)‖ ≤ 2*(n+1:ℝ) := by
  cases i
  · rw [stair_cross,norm_zero]; positivity
  by_cases h : d = e
  · rw [h,bracket_def,sub_self,norm_zero]; positivity
  rw [show d = !e by cases d <;> cases e <;> simp_all,ladder_bracket,norm_smul,norm_mul,
    norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show ‖sign e‖ = 1 by cases e <;> simp [sign],mul_one]
  exact mul_le_mul_of_nonneg_left (axis_norm _ _) (by norm_num)

theorem toward_axis (n : ℕ) (i e : Bool) :
    ‖bracket (axis n i) (ladder n true e)‖ ≤ 2*(n+1:ℝ) := by
  cases i
  · rw [axis_cross,norm_zero]; positivity
  rw [ladder_comm,norm_smul,show ‖sign e‖=1 by cases e <;> simp [sign],one_mul]
  linarith [ladder_norm n true e]

end Coupled

end Exciton
