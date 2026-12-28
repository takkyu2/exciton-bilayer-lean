module

public import Exciton.WellPair

/-! Parity selection for a single transfer and its local similarity generator. -/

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

def Flips (S B : Mat I) := S*B = -(B*S)

namespace Flips

omit [DecidableEq I] in
theorem mul_right (h : Flips S B) (hc : Commute S C) : Flips S (B*C) := by
  rw [Flips,← Matrix.mul_assoc,h,Matrix.neg_mul,Matrix.mul_assoc B,hc.eq,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem mul_left (h : Flips S B) (hc : Commute S C) : Flips S (C*B) := by
  rw [Flips,← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,h,Matrix.mul_neg,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem sub (h : Flips S B) (k : Flips S C) : Flips S (B-C) := by
  rw [Flips,Matrix.mul_sub,h,k,Matrix.sub_mul,neg_sub,neg_sub_neg]

theorem ad (h : Flips S B) (hc : Commute S C) : Flips S (bracket B C) :=
  (h.mul_right hc).sub (h.mul_left hc)

omit [DecidableEq I] in
theorem sandwich (h : Flips S B) (hp : S*P = P) (hq : P*S = P) : P*B*P = 0 := by
  have ht : P*B*P = -(P*B*P) := by
    calc
      _ = (P*S)*B*P := by rw [hq]
      _ = _ := by rw [Matrix.mul_assoc P S,h,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,
        Matrix.mul_assoc B,hp,Matrix.mul_assoc]
  have hz : (2:ℂ) • (P*B*P) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero]; exact ht
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end Flips

theorem Well.pivot_flips {γ : ℝ} (h : Well A P γ) (hs : Commute S A) (hh : Flips S B) :
    Flips S (h.pivot B) := by
  have hg : Commute S (green h.adj) := (diagFun_commutes h.adj _ hs.symm).symm
  have hp := (h.projection_commutes hs.symm).symm
  exact ((hh.mul_left hg).mul_right hp).sub ((hh.mul_left hp).mul_right hg)


end Circuit

end Exciton
