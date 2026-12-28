module

public import Exciton.SquallScalar
public import Exciton.SquallCost

/-! A uniform centered difference inequality before summing over residual sectors. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}


def remnant (x : E) := ‖x‖^2 * Real.exp (-(‖x‖^2)/4)

omit [InnerProductSpace ℝ E] in
theorem shell_pos (f : E → ℝ) (x : E) : 0 < shell f x := Real.exp_pos _

theorem rate_neg (g : E → E) (x y : E) : rate g x (-y) = -rate g x y := by
  rw [rate,rate,dot_swap,map_neg,dot_swap]

theorem Jet.even_pair (j : Jet f g H D) (hd : D ≤ 1/16) (x y : E) :
    shell f (x+y) + shell f (x-y) ≤
      shell f x * Real.exp (-(‖y‖^2)/4) * (2 + rate g x y ^ 2 * Real.exp |rate g x y|) := by
  have he := j.increment hd x (-y)
  rw [rate_neg,norm_neg,neg_neg,← sub_eq_add_neg] at he
  refine (add_le_add (j.increment hd x y) he).trans ?_
  rw [← mul_add,add_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (exp_fold _) (mul_nonneg (shell_pos ..).le (Real.exp_pos _).le)

theorem Jet.price (j : Jet f g H D) (hd : D ≤ 1/16)
    (hx : dot x (g 0) = 0) (hy : dot y (g 0) = 0) (hs : ‖y‖ ≤ 1/4) :
    shell f x * (rate g x y ^ 2 * Real.exp |rate g x y|) ≤
      shell f 0 * (12 * ‖y‖^2 * remnant x) := by
  have hr : |rate g x y| ≤ 2 * ‖y‖ * ‖x‖ :=
    (j.tilt x y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_right (j.envelope hd hx) (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (exp_tail (norm_nonneg _) hs hr) (shell_pos ..).le

theorem Jet.paired (j : Jet f g H D) (hd : D ≤ 1/16)
    (hx : dot x (g 0) = 0) (hy : dot y (g 0) = 0) (hs : ‖y‖ ≤ 1/4) :
    shell f (x+y)+shell f (x-y) ≤ (2-‖y‖^2/4)*shell f x +
      12 * ‖y‖^2 * (shell f 0 * remnant x) := by
  have he : Real.exp (-(‖y‖^2)/4) ≤ 1 - ‖y‖^2/4/2 := by
    rw [neg_div]
    exact exp_dip (by positivity)
      (by linarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2])
  have hk := mul_le_mul_of_nonneg_left he (shell_pos f x).le
  have hl : shell f x * Real.exp (-(‖y‖^2)/4) ≤ shell f x :=
    (mul_le_of_le_one_right (shell_pos ..).le (he.trans (by linarith only [sq_nonneg ‖y‖])))
  have hp := mul_le_mul_of_nonneg_right hl
    (by positivity : 0 ≤ rate g x y ^ 2 * Real.exp |rate g x y|)
  linarith only [j.even_pair hd x y,hk,hp,j.price hd hx hy hs]


end Exciton.Glaze
