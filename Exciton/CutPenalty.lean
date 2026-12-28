module

public import Exciton.CutMass

/-! An excitation penalty and the cost of restoring the lost incident bonds, on separate supports. -/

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

omit [DecidableEq I] in
theorem compress_le (hq : Cut Q) (he : A ≤ B) : Q*A*Q ≤ Q*B*Q := by
  have hp := (Matrix.le_iff.mp he).conjTranspose_mul_mul_same Q
  rwa [hq.adj.eq,Matrix.mul_sub,Matrix.sub_mul,← Matrix.le_iff] at hp

theorem charge_high (hq : Cut Q) (ha : A.IsHermitian) (hc : Commute A Q) (hd : Commute B Q)
    (hx : A + x • R ≤ B + G + z • (1:Mat I)) (hr : Q*R = Q) (hg : Q*G = 0) :
    massOf Q A ≤ Real.exp (z-x) * massOf Q B := by
  rw [← mass_shift]
  refine mass_le hq ha hc (hd.add_left ((Commute.one_left _).smul_left _)) ?_
  have hs := compress_le hq hx
  simp only [Matrix.mul_add,Matrix.mul_smul,hr,hg,add_zero,Matrix.mul_one,
    Matrix.add_mul,Matrix.smul_mul,hq.square] at hs
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,Matrix.smul_mul,
    hq.square,sub_smul,← add_sub_assoc,le_sub_iff_add_le]
  exact hs

theorem fill_low (hq : Cut Q) (hb : B.IsHermitian) (hc : Commute A Q) (hd : Commute B Q)
    (hx : B ≤ A + H + z • (1:Mat I)) (hh : Q*H = 0) :
    massOf Q B ≤ Real.exp z * massOf Q A := by
  rw [← mass_shift]
  refine mass_le hq hb hd (hc.add_left ((Commute.one_left _).smul_left _)) ?_
  have hs := compress_le hq hx
  rwa [Matrix.mul_add,Matrix.mul_add,hh,add_zero,← Matrix.mul_add] at hs

theorem mass_split (Q P A : Mat I) :
    massOf Q A = massOf (Q*P) A + massOf (Q*(1-P)) A := by
  rw [massOf,massOf,massOf,← Complex.add_re,← trace_add,← Matrix.mul_add,← Matrix.mul_add,
    add_sub_cancel,Matrix.mul_one]


end Defect

end Exciton
