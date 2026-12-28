module

public import Exciton.Peierls

/-! A dimension-only entropy bound when a trial vector has zero energy. -/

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

theorem entropy (ha : A.IsHermitian) (hp : Cut P) (hc : Commute A P)
    (hm : 1 ≤ massOf P A) (hd : Fintype.card I ≤ Real.exp x) :
    -mean A P A ≤ x * massOf P A := by
  have hz : (0:Mat I).IsHermitian := by simp [IsHermitian]
  have hd' : massOf P 0 ≤ Real.exp x := by
    refine (mass_mono hz hp.le).trans ?_
    simpa only [massOf,exp_zero,Matrix.one_mul,trace_one,Complex.natCast_re] using hd
  have ht := peierls ha hz hp hc (-x)
  rw [zero_sub,map_neg] at ht
  have hv := ht.trans (mul_le_mul_of_nonneg_left hd' (Real.exp_pos _).le)
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hv
  linarith only [hv,hm]

theorem dimension (I : Type) [Fintype I] :
    (Fintype.card (Fock I) : ℝ) ≤ Real.exp (2 * (Fintype.card I:ℝ)) := by
  have he := Real.add_one_le_exp (1:ℝ)
  have hh : (2:ℝ) ≤ Real.exp 1 := by linarith
  rw [two_mul,Real.exp_add]
  have hs : (2:ℝ)^Fintype.card I ≤ Real.exp (Fintype.card I:ℝ) := by
    simpa only [← Real.exp_nat_mul,mul_one] using
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh (Fintype.card I)
  simp only [Fock,Fintype.card_prod,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul hs hs (by positivity) (Real.exp_pos _).le

end Thermal

end Exciton
