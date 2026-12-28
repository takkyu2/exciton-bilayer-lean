module

public import Exciton.SolarMass
public import Exciton.SolarStep

/-! Interval integrals for comparing logistic quadrature to a cosine. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}

open intervalIntegral


variable {f g : ℝ → ℝ}

@[fun_prop] theorem den_cont (R : ℝ) : Continuous (density R) := by unfold density; fun_prop
@[fun_prop] theorem step_cont : Continuous step :=
  continuous_iff_continuousAt.mpr fun t => (step_deriv t).continuousAt
@[fun_prop] theorem bell_cont : Continuous bell :=
  continuous_iff_continuousAt.mpr fun t => (bell_deriv t).continuousAt

theorem area (a b : ℝ) (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t) t) :
    (∫ t in a..b, g t) = f b-f a :=
  integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hg.intervalIntegrable ..)

theorem area_le (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t ∈ Set.Icc a b, |f t| ≤ g t) :
    |∫ t in a..b, f t| ≤ ∫ t in a..b, g t := by
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (integral_mono_on hab
    (hf.norm.intervalIntegrable ..) (hg.intervalIntegrable ..) fun t ht => ?_)
  exact h t ht

theorem den_deriv (R x : ℝ) : HasDerivAt (density R) (sin (x/R)/R) x := by
  convert ((hasDerivAt_id' x).div_const R).cos.const_sub 1 using 1
  · rfl
  ring

def rise (R t : ℝ) := sin (t/R)/R
def roll (h y t : ℝ) := step (h*(y-t))
def bump (h y t : ℝ) := h * bell (h*(y-t))

@[fun_prop] theorem rise_cont (R : ℝ) : Continuous (rise R) := by unfold rise; fun_prop
@[fun_prop] theorem roll_cont (h y : ℝ) : Continuous (roll h y) := by unfold roll; fun_prop
@[fun_prop] theorem bump_cont (h y : ℝ) : Continuous (bump h y) := by unfold bump; fun_prop

theorem roll_deriv (h y t : ℝ) : HasDerivAt (roll h y) (-bump h y t) t := by
  have ht := (step_deriv (h*(y-t))).comp t (((hasDerivAt_id' t).const_sub y).const_mul h)
  convert ht using 1
  · rfl
  unfold bump
  ring

theorem ibp (hR : 0 < R) (h y : ℝ) :
    (∫ t in (0:ℝ)..period R, bump h y t * density R t) =
      ∫ t in (0:ℝ)..period R, roll h y t * rise R t := by
  have ht (t : ℝ) : HasDerivAt (fun t => roll h y t * density R t)
      (roll h y t * rise R t - bump h y t * density R t) t := by
    convert (roll_deriv h y t).fun_mul (den_deriv R t) using 1
    unfold rise
    ring
  have he := area 0 (period R) (by fun_prop) ht
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..),den_full hR,den_zero,mul_zero,mul_zero,
    sub_zero,sub_eq_zero] at he
  exact he.symm

end Exciton.Solis
