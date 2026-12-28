module

public import Mathlib

/-! The increasing primitive of the missing curvature of a cosine bond. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def period (R : ℝ) := 2*π*R
def mass (R y : ℝ) := y - R * sin (y/R)
def density (R y : ℝ) := 1 - cos (y/R)
def cost (R y : ℝ) := R^2 * density R y
def primitive (R y : ℝ) := y^2/2 - cost R y

theorem period_pos (hR : 0 < R) : 0 < period R := by unfold period; positivity

theorem mass_zero (R : ℝ) : mass R 0 = 0 := by simp [mass]
theorem den_zero (R : ℝ) : density R 0 = 0 := by simp [density]

theorem den_nn (R y : ℝ) : 0 ≤ density R y := sub_nonneg.mpr (cos_le_one _)
theorem den_two (R y : ℝ) : density R y ≤ 2 := by
  unfold density
  linarith only [neg_one_le_cos (y/R)]

theorem den_lip (hR : 0 < R) (x y : ℝ) :
    |density R x - density R y| ≤ |x-y|/R := by
  rw [density,density,sub_sub_sub_cancel_left,abs_sub_comm]
  simpa only [← sub_div,abs_div,abs_of_pos hR] using abs_cos_sub_cos_le (x/R) (y/R)

theorem mass_deriv (hR : 0 < R) (x : ℝ) : HasDerivAt (mass R) (density R x) x := by
  have ht := (hasDerivAt_id' x).div_const R
  have hh := (hasDerivAt_id' x).fun_sub (ht.sin.const_mul R)
  convert hh using 1
  · rfl
  unfold density
  field_simp

theorem primitive_deriv (x : ℝ) : HasDerivAt (primitive R) (mass R x) x := by
  have ht := (hasDerivAt_id' x).div_const R
  have hh := (((hasDerivAt_id' x).pow 2).div_const 2).fun_sub
    ((ht.cos.const_sub 1).const_mul (R^2))
  convert hh using 1
  · rfl
  unfold mass
  field_simp
  ring

theorem mass_strict (hR : 0 < R) : StrictMono (mass R) := by
  intro x y hxy
  have hs : sin (y/R) - sin (x/R) < (y/R)-(x/R) := by
    have hu := sub_pos.mpr (div_lt_div_of_pos_right hxy hR)
    have hv : 0 < (y/R - x/R)/2 := by positivity
    rw [sin_sub_sin]
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hh := abs_sin_lt_abs hv.ne'
    rw [abs_of_pos hv] at hh
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans_lt (by linarith)
  rw [← sub_div,lt_div_iff₀ hR] at hs
  unfold mass
  linarith

theorem mass_flip (hR : 0 < R) (x : ℝ) :
    mass R (period R-x) = period R - mass R x := by
  rw [mass,mass,sub_div,period,mul_div_cancel_right₀ _ hR.ne',sin_two_pi_sub]
  ring

theorem mass_full (hR : 0 < R) : mass R (period R) = period R := by
  simpa only [sub_zero,mass_zero] using mass_flip hR 0

theorem den_full (hR : 0 < R) : density R (period R) = 0 := by
  rw [density,period,mul_div_cancel_right₀ _ hR.ne',cos_two_pi,sub_self]

theorem mass_small (hR : 0 < R) (hx : 0 ≤ x) : mass R x ≤ x^2/R := by
  rcases hx.eq_or_lt with rfl|hx
  · simp [mass_zero]
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (mass R) (density R) hx
    (continuous_iff_continuousAt.mpr fun t => (mass_deriv hR t).continuousAt).continuousOn
    (fun t _ => mass_deriv hR t)
  rw [mass_zero,sub_zero,sub_zero] at he
  have hh := den_lip hR t 0
  rw [den_zero,sub_zero,abs_of_nonneg (den_nn ..),sub_zero,abs_of_pos ht.1,he] at hh
  have hk := hh.trans (div_le_div_of_nonneg_right ht.2.le hR.le)
  rw [div_le_iff₀ hx,div_mul_eq_mul_div,← sq] at hk
  exact hk

end Exciton.Solis
