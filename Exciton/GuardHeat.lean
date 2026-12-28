module

public import Exciton.CornerTrace

/-! Two-sided partition estimates retaining the actual high energy penalty. -/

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

def sumHeat (β : ℝ) (A : Mat I) := (exp ((-β) • A)).trace.re

theorem Guard.thermal (h : Guard (A-B) (C + t • (1:Mat I)))
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hc : C.IsHermitian)
    {β : ℝ} (he : 0 ≤ β) :
    Real.exp (-(β*t)) * sumHeat β (B+C) ≤ sumHeat β A ∧
      sumHeat β A ≤ Real.exp (β*t) * sumHeat β (B-C) := by
  have ht := h.scale (-β)
  rw [abs_neg,abs_of_nonneg he,smul_add,smul_smul] at ht
  have hh : ((-β) • (A-B)).IsHermitian := (ha.sub hb).smul (by simp [IsSelfAdjoint])
  have hs := ht.lower
  have hu := ht.upper
  rw [symm_self hh,smul_sub] at hs hu
  unfold sumHeat
  constructor
  · rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    apply trace_upper ((hb.add hc).smul (by simp [IsSelfAdjoint]))
    rw [smul_add,neg_smul β C]
    rw [neg_add,le_sub_iff_add_le] at hs
    rw [← sub_le_iff_le_add]
    convert hs using 1
    abel
  apply trace_upper (ha.smul (by simp [IsSelfAdjoint]))
  rw [smul_sub,neg_smul β C,sub_neg_eq_add]
  rw [sub_le_iff_le_add] at hu
  convert hu using 1
  abel


end Circuit

end Exciton
