module

public import Exciton.SpinLower

/-! Trace order on a common reducing subspace, with the inactive dimension canceled exactly. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}

def massOf (P A : Mat I) := (exp A * P).trace.re

theorem mass_ge (hp : Cut P) (ha : A.IsHermitian) : 0 ≤ massOf P A :=
  (Magnet.positive_trace (exp_positive ha).posSemidef (Matrix.nonneg_iff_posSemidef.mp hp.ge)).1

theorem cut_exp (hp : Cut P) (hc : Commute A P) :
    exp (P*A*P) = exp A * P + (1-P) := by
  have hl : Through P (P*A*P) A := by
    rw [Through,Matrix.mul_assoc (P*A),hp.square,hc.symm.eq,Matrix.mul_assoc,hp.square,hc.eq]
  have hr : Through (1-P) (P*A*P) 0 := by
    rw [Through,Matrix.mul_assoc,hp.zero,Matrix.mul_zero,Matrix.mul_zero]
  have hh := congrArg₂ (· + ·) hl.exp hr.exp
  rw [(show Through P A A from hc.eq).exp]
  simpa only [← Matrix.mul_add,exp_zero,Matrix.mul_one,Matrix.one_mul,add_sub_cancel] using hh

theorem mass_le (hp : Cut P) (ha : A.IsHermitian) (hc : Commute A P) (hd : Commute B P)
    (hle : P*A*P ≤ P*B*P) : massOf P A ≤ massOf P B := by
  have hs : (P*A*P).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hp.adj.eq,ha.eq,Matrix.mul_assoc]
  have hh := trace_order hs hle
  rw [cut_exp hp hc,cut_exp hp hd,trace_add,trace_add,Complex.add_re,Complex.add_re] at hh
  exact le_of_add_le_add_right hh

theorem mass_shift (P A : Mat I) (x : ℝ) :
    massOf P (A + x • 1) = Real.exp x * massOf P A := by
  rw [massOf,massOf,Matrix.exp_add_of_commute _ _ ((Commute.one_right A).smul_right _),
    exp_real_one,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,trace_smul,Complex.smul_re,
    smul_eq_mul]


end Defect

end Exciton
