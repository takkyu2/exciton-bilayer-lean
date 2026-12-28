module

public import Exciton.Ray

/-! A strictly positive reference profile on the angular square, with a pointwise error measured against the dilated profile. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}
variable {u θ : Tilt} {t : ℝ}
open intervalIntegral

variable [Nonempty J]

theorem exponent_control (h : Window q p β M) (hu : Saddle q p β u)
    (hθ : ∀ b, |θ b| ≤ π) :
    ‖(∫ t in (0:ℝ)..1, velocitySum q p u θ t) + ↑(loss (weightSum q p u) θ)‖ ≤
      loss (weightSum q p u) θ / 128 := by
  have hb := ray_cont (h.along hu θ)
  rw [← drag_integral,← intervalIntegral.integral_add (hb.intervalIntegrable ..)
    ((drag_cont _ _).intervalIntegrable ..)]
  have he := size_loss (lower_pos β h.pos).le (weight_lower h u) hθ
  have hl := mul_le_mul_of_nonneg_right (tiny_gain h.cold h.pos) (sq_nonneg (size θ))
  have hL := loss_nonneg (fun b => (lower_pos β h.pos).le.trans (weight_lower h u b)) θ
  refine (norm_integral_le_of_norm_le_const (C := 2 * tiny β M * size θ ^ 2) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact speed_error h hu θ ⟨ht.1.le,ht.2⟩
  rw [sub_zero,abs_one,mul_one]
  linarith

def bell (q : J → Q) (p : J → ℂ) (u θ : Tilt) :=
  ‖series q p (atReal u)‖ * Real.exp (-loss (weightSum q p u) θ)

omit [Nonempty J] in
theorem bell_nonneg (q : J → Q) (p : J → ℂ) (u θ : Tilt) : 0 ≤ bell q p u θ :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem Tube.real_positive (h : Tube q p β M) (u : Tilt) : 0 < series q p (atReal u) := by
  rw [← atReal_axes u false]
  exact series_positive h.coeff q _ _ _

theorem bell_error (h : Window q p β M) (hu : Saddle q p β u)
    (hθ : ∀ b, |θ b| ≤ π) :
    ‖series q p (path u θ 1) - ↑(bell q p u θ)‖ ≤ bell q p u (half θ) / 32 := by
  have hk (b) := (lower_pos β h.pos).le.trans (weight_lower h u b)
  have he := exp_loss (loss_nonneg hk θ) (loss_half hk hθ) (exponent_control h hu hθ)
  rw [h.ray hu,bell,bell,ofReal_mul,← positive_eq_norm (h.real_positive u),
    ← mul_sub,norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

theorem bell_estimate (h : Window q p β M) (hu : Saddle q p β u)
    (hθ : ∀ b, |θ b| ≤ π) :
    bell q p u θ ≤ (series q p (path u θ 1)).re + bell q p u (half θ) / 32 ∧
    ‖series q p (path u θ 1)‖ ≤ bell q p u θ + bell q p u (half θ) / 32 := by
  have he := bell_error h hu hθ
  constructor
  · have hh := (Complex.abs_re_le_norm _).trans he
    rw [Complex.sub_re,ofReal_re] at hh
    linarith [abs_le.mp hh]
  have ht := (norm_sub_norm_le ..).trans he
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bell_nonneg ..)] at ht
  linarith

end Exciton.Cold
