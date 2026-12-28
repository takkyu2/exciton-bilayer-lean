module

public import Exciton.PartsEnergy
public import Exciton.Bounds

/-! Trace monotonicity for Hermitian matrices and an upper estimate for complex heat traces. -/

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

theorem trace_order (ha : A.IsHermitian) (he : A ≤ B) :
    (exp A).trace.re ≤ (exp B).trace.re := by
  let f (x : ℝ) := (exp (A + x • (B-A))).trace.re
  have hp := Matrix.le_iff.mp he
  have hd (x : ℝ) : HasDerivAt f (exp (A + x • (B-A)) * (B-A)).trace.re x :=
    pressure_re (by simpa only [one_smul] using!
      (((hasDerivAt_id' x).smul_const (B-A)).const_add A))
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt)
    intro x
    rw [(hd x).deriv]
    exact (Magnet.positive_trace (exp_positive (ha.add
      (hp.isHermitian.smul (k:=x) (by simp [IsSelfAdjoint])))).posSemidef hp).1
  simpa [f] using hm (show (0:ℝ) ≤ 1 by norm_num)

theorem trace_offset (A : Mat I) (t : ℝ) :
    (exp (A + t • (1:Mat I))).trace.re = Real.exp t * (exp A).trace.re := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _),
    exp_real_one,Matrix.mul_smul,Matrix.mul_one,trace_smul,Complex.smul_re,smul_eq_mul]

theorem trace_upper (ha : A.IsHermitian) (he : A ≤ B + t • (1:Mat I)) :
    (exp A).trace.re ≤ Real.exp t * (exp B).trace.re :=
  (trace_order ha he).trans_eq (trace_offset ..)

theorem trace_complex [Nonempty I] (he : symmPart A ≤ B + t • (1:Mat I)) :
    ‖(exp A).trace‖ ≤ Real.exp t * (exp B).trace.re := by
  have hs : (symmPart A).IsHermitian := by simp [IsHermitian,symmPart,add_comm]
  have hx := insertion Bound.one zero_le_one A
  rw [Matrix.mul_one,one_mul] at hx
  exact hx.trans (trace_upper hs he)


end Circuit

end Exciton
