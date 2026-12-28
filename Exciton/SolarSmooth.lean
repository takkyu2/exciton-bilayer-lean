module

public import Exciton.SolarArea

/-! The deviation of the smoothed density is bounded by two logistic tail integrals. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}

open intervalIntegral


theorem roll_left (hh : 0 < h) (a y : ℝ) :
    (∫ t in a..y, (1-roll h y t)) ≤ 1/h := by
  have hd (t : ℝ) : HasDerivAt (fun z => soft (h*(z-y))/h) (1-roll h y t) t := by
    have ht := (soft_deriv (h*(t-y))).comp t (((hasDerivAt_id' t).sub_const y).const_mul h)
    convert ht.div_const h using 1
    · rfl
    unfold roll
    rw [show h*(t-y) = -(h*(y-t)) by ring,step_flip]
    field_simp
  rw [area a y (by fun_prop) hd,sub_self,mul_zero,← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [soft_pos (h*(a-y)),soft_le 0,exp_zero]) hh.le

theorem roll_right (hh : 0 < h) (b y : ℝ) :
    (∫ t in y..b, roll h y t) ≤ 1/h := by
  have hd (t : ℝ) : HasDerivAt (fun z => -(soft (h*(y-z)))/h) (roll h y t) t := by
    have ht := (soft_deriv (h*(y-t))).comp t (((hasDerivAt_id' t).const_sub y).const_mul h)
    convert ht.fun_neg.div_const h using 1
    · rfl
    unfold roll
    field_simp
  rw [area y b (roll_cont ..) hd,sub_self,mul_zero,← sub_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [soft_pos (h*(y-b)),soft_le 0,exp_zero]) hh.le

theorem rise_bound (hR : 0 < R) (t : ℝ) : |rise R t| ≤ 1/R := by
  rw [rise,abs_div,abs_of_pos hR]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) hR.le

theorem blur (hR : 0 < R) (hh : 0 < h) (hy : y ∈ Set.Icc 0 (period R)) :
    |(∫ t in (0:ℝ)..period R, bump h y t * density R t) - density R y| ≤
      2/(h*R) := by
  have hl : |(∫ t in (0:ℝ)..y, roll h y t * rise R t) - density R y| ≤ (1/R)*(1/h) := by
    have hd (t : ℝ) : HasDerivAt (density R) (rise R t) t := den_deriv _ _
    have he := area 0 y (rise_cont _) hd
    rw [den_zero,sub_zero] at he
    rw [← he,← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
      ((rise_cont _).intervalIntegrable ..)]
    refine (area_le (g:=fun t => (1/R)*(1-roll h y t)) hy.1 (by fun_prop) (by fun_prop)
      (fun t _ => ?_)).trans ?_
    · rw [show roll h y t * rise R t - rise R t =
          -(rise R t * (1-roll h y t)) by ring,abs_neg,abs_mul,
        abs_of_nonneg (show 0 ≤ 1-roll h y t from sub_nonneg.mpr (step_lt _).le)]
      exact mul_le_mul_of_nonneg_right (rise_bound hR t) (sub_nonneg.mpr (step_lt _).le)
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (roll_left hh ..) (by positivity)
  have hr : |∫ t in y..period R, roll h y t * rise R t| ≤ (1/R)*(1/h) := by
    refine (area_le (g:=fun t => (1/R)*roll h y t) hy.2 (by fun_prop) (by fun_prop)
      (fun t _ => ?_)).trans ?_
    · rw [abs_mul,mul_comm,abs_of_pos (show 0 < roll h y t from step_pos _)]
      exact mul_le_mul_of_nonneg_right (rise_bound hR t) (step_pos _).le
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (roll_right hh ..) (by positivity)
  rw [ibp hR,← integral_add_adjacent_intervals (b:=y)
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    add_sub_right_comm]
  exact (abs_add_le ..).trans ((add_le_add hl hr).trans (le_of_eq (by ring)))

end Exciton.Solis
