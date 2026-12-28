module

public import Exciton.SpinGap

/-! Dimension-free Hilbert operator norm estimates for the real and complex similarity transforms. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

theorem exp_norm [Nonempty I] (A : Mat I) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (expSeries_hasSum_exp (𝕂:=ℝ) A).norm_le_of_bounded (expSeries_hasSum_exp (𝕂:=ℝ) ‖A‖)
  intro n
  rw [expSeries_apply_eq,expSeries_apply_eq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

theorem exp_small [Nonempty I] (ha : ‖A‖ ≤ 1) : ‖exp A‖ ≤ 3 :=
  (exp_norm A).trans ((Real.exp_le_exp.mpr ha).trans (by linarith [Real.exp_one_lt_d9]))

theorem norm_bracket (A B : Mat I) : ‖bracket A B‖ ≤ 2*‖A‖*‖B‖ := by
  change ‖A*B-B*A‖ ≤ _
  exact (norm_sub_le ..).trans (((add_le_add (norm_mul_le ..) (norm_mul_le ..))).trans (by
    rw [mul_comm ‖B‖,← two_mul,mul_assoc]))

def actBy (S B : Mat I) := exp S * B * exp (-S)

theorem action_norm [Nonempty I] (h : ‖S‖ ≤ 1) (B : Mat I) :
    ‖actBy S B‖ ≤ 9 * ‖B‖ := by
  calc
    _ ≤ (‖exp S‖ * ‖B‖) * ‖exp (-S)‖ := (norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
    _ ≤ (3 * ‖B‖) * 3 := by
      gcongr
      · exact exp_small h
      · exact exp_small (by rwa [norm_neg])
    _ = _ := by ring

theorem turn_inverse (S : Mat I) : exp S * exp (-S) = 1 := by
  rw [← Matrix.exp_add_of_commute S (-S) (Commute.refl S).neg_right,add_neg_cancel,exp_zero]

theorem actBy_prod (S A B : Mat I) : actBy S (A*B) = actBy S A * actBy S B := by
  have hx := turn_inverse (-S)
  rw [neg_neg] at hx
  simp only [actBy,Matrix.mul_assoc,← Matrix.mul_assoc (exp (-S)) (exp S),hx,Matrix.one_mul]


end Virtual

end Exciton
