module

public import Exciton.TraceOrder

/-! Trace invariance under a number-preserving similarity, including complex generators. -/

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

def corner (W : Matrix I J ℂ) (A : Mat I) := Wᴴ*A*W

omit [DecidableEq I] in
theorem close (hw : Wᴴ * W = 1) (ha : Commute A (W*Wᴴ)) :
    Through W A (corner W A) := by
  rw [Through,corner,← Matrix.mul_assoc W,← Matrix.mul_assoc,← ha.eq,Matrix.mul_assoc,
    Matrix.mul_assoc W,hw,Matrix.mul_one]

omit [DecidableEq I] in
theorem closed (hw : Wᴴ * W = 1) {B : Mat J} (ha : Through W A B) : corner W A = B := by
  rw [corner,Matrix.mul_assoc,ha,← Matrix.mul_assoc,hw,Matrix.one_mul]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem corner_adj (ha : A.IsHermitian) (W : Matrix I J ℂ) :
    (corner W A).IsHermitian := by
  simp only [IsHermitian,corner,conjTranspose_mul,conjTranspose_conjTranspose,ha.eq,Matrix.mul_assoc]

theorem through_action (hw : Wᴴ * W = 1) (hs : Commute S (W*Wᴴ)) (ha : Commute A (W*Wᴴ)) :
    corner W (actBy S A) = actBy (corner W S) (corner W A) :=
  closed hw (((close hw hs).exp.mul (close hw ha)).mul (close hw hs).neg.exp)

theorem action_trace (S A : Mat I) (t : ℝ) :
    (exp (t • actBy S A)).trace = (exp (t • A)).trace := by
  have hh : Through (exp S) (actBy S A) A := by
    have hv := turn_inverse (-S)
    rw [neg_neg] at hv
    rw [Through,actBy,Matrix.mul_assoc,hv,Matrix.mul_one]
  have he := congrArg (fun B : Mat I => (B * exp (-S)).trace) (show exp (t • actBy S A)*exp S = exp S*exp (t • A) from (hh.real t).exp)
  simp only [Matrix.mul_assoc,turn_inverse,Matrix.mul_one] at he
  rw [he,← Matrix.mul_assoc,trace_mul_cycle]
  have hv := turn_inverse (-S)
  rw [neg_neg] at hv
  rw [hv,Matrix.one_mul]


end Circuit

end Exciton
