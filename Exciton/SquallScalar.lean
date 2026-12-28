module

public import Exciton.HailTaylor

/-! Global inequalities for the even part of an exponential displacement. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}


theorem exp_fold (t : ℝ) :
    Real.exp t + Real.exp (-t) ≤ 2 + t^2 * Real.exp |t| := by
  suffices h : ∀ r : ℝ, 0 ≤ r → Real.exp r + Real.exp (-r) ≤ 2 + r^2 * Real.exp r by
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht]
      exact h t ht
    rw [abs_of_nonpos ht,add_comm]
    simpa only [neg_neg,neg_sq] using h (-t) (neg_nonneg.mpr ht)
  intro r hr
  have ht : 0 ≤ 1-Real.exp (-r) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hb : 1-Real.exp (-r) ≤ r := by linarith only [Real.add_one_le_exp (-r)]
  have he : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h₁ : Real.exp (-r)^2 * Real.exp r = Real.exp (-r) := by
    rw [sq,mul_assoc,he,mul_one]
  linarith only [he,h₁,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hb 2) (Real.exp_pos r).le]

theorem exp_dip (hu : 0 ≤ u) (hu' : u ≤ 1) : Real.exp (-u) ≤ 1-u/2 := by
  have hn := Real.add_one_le_exp u
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos u)]
  have hp : 0 ≤ 1-u/2 := by linarith
  linarith only [mul_le_mul_of_nonneg_right hn hp,mul_le_mul_of_nonneg_left hu' hu]

theorem exp_tail (hu : 0 ≤ u) (hv' : v ≤ 1/4)
    (hd : |d| ≤ 2*v*u) :
    Real.exp (-(3/8)*u^2) * (d^2 * Real.exp |d|) ≤ 12 * v^2 * (u^2 * Real.exp (-(u^2)/4)) := by
  have ht : -(3/8)*u^2 + |d| ≤ 1 + -(u^2)/4 := by
    linarith only [hd,mul_le_mul_of_nonneg_right hv' hu,sq_nonneg (u-2)]
  have he := Real.exp_le_exp.mpr ht
  rw [Real.exp_add 1] at he
  have hx : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
  have hy := he.trans (mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hh
  rw [mul_left_comm,← Real.exp_add]
  refine (mul_le_mul hh hy (Real.exp_pos _).le (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)


end Exciton.Glaze
