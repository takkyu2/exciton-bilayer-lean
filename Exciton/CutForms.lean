module

public import Exciton.HeatAbsorb
public import Exciton.LieTruncate

/-! Commuting projections and comparison of suppressed blocks in matrix order. -/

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

structure Cut (P : Mat I) : Prop where
  adj : P.IsHermitian
  square : P*P = P

namespace Cut

omit [DecidableEq I] in
theorem ge (h : Cut P) : 0 ≤ P := by
  have ht := (posSemidef_conjTranspose_mul_self P).nonneg
  rwa [h.adj.eq,h.square] at ht

theorem flip (h : Cut P) : Cut (1-P) := by
  constructor
  · rw [IsHermitian,conjTranspose_sub,conjTranspose_one,h.adj.eq]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero]

theorem le (h : Cut P) : P ≤ 1 := sub_nonneg.mp h.flip.ge

theorem norm_le (h : Cut P) : ‖P‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self P
  rw [h.adj.eq,h.square] at he
  nlinarith

theorem zero (h : Cut P) : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,h.square,sub_self]

theorem zero' (h : Cut P) : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,h.square,sub_self]

omit [DecidableEq I] in
theorem joint (h : Cut P) (k : Cut Q) (hc : Commute P Q) : Cut (P*Q) := by
  constructor
  · rw [IsHermitian,conjTranspose_mul,h.adj.eq,k.adj.eq,hc.eq]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hc.symm.eq,Matrix.mul_assoc P Q Q,k.square,
    ← Matrix.mul_assoc,h.square]

theorem union_le (h : Cut P) (k : Cut Q) (hc : Commute P Q) :
    1-P*Q ≤ (1-P)+(1-Q) := by
  have hh : Commute (1-P) (1-Q) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)
  rw [← sub_nonneg]
  convert (h.flip.joint k.flip hh).ge using 1
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  abel

end Cut


end Circuit

end Exciton
