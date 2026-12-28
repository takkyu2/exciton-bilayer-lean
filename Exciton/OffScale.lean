module

public import Exciton.LogSpin

/-! A local interaction with zero low-low block costs a gap fraction and a quadratic scalar. -/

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

theorem screen_bound (hp : Cut P) (hz : P*M*P = 0) (hm : ‖M‖ ≤ b)
    (hc : 0 < c) (hg : 3*b ≤ γ*c) (ht : c*|t| ≤ 1) :
    Guard (t • M) (γ • (1-P) + (γ*c^2*t^2) • (1:Mat I)) := by
  have hs : |c*t| ≤ 1 := by rwa [abs_mul,abs_of_pos hc]
  have he := ((Guard.norm (hp.mixed_norm hs hm)).sandwich (hp.screen_adj (c*t))).scale (1/c)
  rw [hp.screen_mix,hz,sub_zero,smul_smul,show 1/c*(c*t) = t by field_simp,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hp.screen_square,smul_smul,
    abs_of_pos (by positivity : 0 < 1/c)] at he
  have hx : 0 ≤ (1-P) + (c*t)^2 • P :=
    add_nonneg hp.flip.ge (smul_nonneg (sq_nonneg _) hp.ge)
  have hy : 1/c*(3*b) ≤ γ := by rw [one_div,inv_mul_eq_div,div_le_iff₀ hc]; exact hg
  have hγ : 0 ≤ γ := by
    have ht' := (norm_nonneg _).trans hm
    exact (show 0 ≤ 1/c*(3*b) by positivity).trans hy
  refine he.expand ((smul_le_smul_of_nonneg_right hy hx).trans ?_)
  rw [smul_add,smul_smul,mul_pow,← mul_assoc]
  exact add_le_add le_rfl (smul_le_smul_of_nonneg_left hp.le (by positivity))

end Thermal

end Exciton
