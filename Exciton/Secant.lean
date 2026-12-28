module

public import Exciton.PatchCanonical

/-! A large local change with bounded cost controls the price of a much smaller step. -/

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
open Magnet
variable {Z : Type} [Fintype Z] [DecidableEq Z] {m k n : ℕ}
variable {f : ℝ → ℝ → ℝ} {ν μ : ℝ}

theorem secant (ha : A.IsHermitian) (hb : B.IsHermitian) (hp : Cut P) (hc : Commute B P)
    (hu : 0 < u) (hh : massOf P (B + u • (B-A)) ≤ u*x * massOf P A) :
    massOf P B ≤ Real.exp x * massOf P A := by
  have he := peierls hb ha hp hc 0
  have hv := peierls hb (hb.add ((hb.sub ha).smul (show IsSelfAdjoint u by simp [IsSelfAdjoint]))) hp hc 0
  rw [add_zero,one_mul,Real.exp_zero,one_mul] at he
  rw [add_zero,one_mul,add_sub_cancel_left,← neg_sub A B,map_smul,map_neg,smul_eq_mul,
    Real.exp_zero,one_mul] at hv
  rw [neg_sub] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp x) (mass_ge hp ha))
  apply le_of_mul_le_mul_left _ hu
  linarith only [mul_le_mul_of_nonneg_left he hu.le,hv,hh,mass_ge hp hb]


end Thermal

end Exciton
