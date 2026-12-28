module

public import Exciton.MeanDensity

/-! Quantitative cancellation of thermal defects and of the tangent error. -/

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

theorem usable {r z L N q w : ℝ} (hq : 0 < q) (hl : 0 ≤ L)
    (he : N*z ≤ L * (w+v)) (hf : q*v ≤ N*r*z) (hs : 2*L*r ≤ q) (hz : 0 ≤ N*z) :
    N*z ≤ 2*L*w := by
  have hh : 2*L*v ≤ N*z := by
    apply le_of_mul_le_mul_left _ hq
    have hj := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*L by positivity)
    have hk := mul_le_mul_of_nonneg_right hs hz
    linarith
  linarith

theorem absorb {r z L N B w : ℝ} (hn : 0 < N) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (he : N*z ≤ 2*L*w)
    (hs : (1+4*L*B*r)*w ≤ B * (N * (Real.exp (4*L*B*r)*v + 2*r*z)))
    (hr : 0 ≤ r) (hv : 0 ≤ v) :
    z ≤ Real.exp (2*L*B*(1+2*r)) * v := by
  have ht : z ≤ 2*L*B*Real.exp (4*L*B*r)*v := by
    apply le_of_mul_le_mul_left _ hn
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+4*L*B*r by positivity)
    have hk := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*L by positivity)
    linarith only [hh,hk]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hv)
  rw [show 2*L*B*(1+2*r)=2*L*B+4*L*B*r by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2*L*B)])
    (Real.exp_pos _).le

end Thermal

end Exciton
