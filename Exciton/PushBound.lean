module

public import Exciton.MovingHeat

/-! Compensate a large endpoint weight by moving the weight continuously along the heat evolution. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}

open intervalIntegral Filter

theorem pushed_shift (A H : Mat I) (u a : ℝ) :
    pushed (A - a • 1) H u = pushed A H u - a • 1 := by
  have hi : exp (u • H) * exp (-(u • H)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  rw [pushed,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hi,
    pushed,sub_add_eq_add_sub]

theorem push_bound [Nonempty I] (h : ∀ u ∈ Set.Icc (0:ℝ) 1, Growth (pushed A H u) a) :
    ‖exp H * exp A‖ ≤ Real.exp a := by
  let X := A - a • (1:Mat I)
  have ho : Continuous (pushed X H) := by unfold pushed; fun_prop
  have he := evolving ho (push_deriv X H) (by simp) (by
    intro u hu
    have ha := h u hu
    have hh : symmPart (pushed A H u - a • 1) = symmPart (pushed A H u) - a • 1 := by
      rw [sub_eq_add_neg,← neg_smul,symm_add,symm_self
        (show ((-a) • (1:Mat I)).IsHermitian from isHermitian_one.smul
          (by simp [IsSelfAdjoint])),neg_smul,sub_eq_add_neg]
    rw [Growth,pushed_shift,hh,zero_smul]
    exact sub_nonpos.mpr ha)
  simp only [one_smul] at he
  have hb : exp A = exp X * Real.exp a • (1:Mat I) := by
    rw [← exp_real_one,← Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      sub_add_cancel]
  rw [hb,Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos a).le]
  exact mul_le_of_le_one_right (Real.exp_pos a).le he

end Thermal

end Exciton
