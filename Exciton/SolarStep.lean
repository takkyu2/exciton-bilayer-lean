module

public import Mathlib

/-! Logistic transitions, their derivatives and their tails. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def step (x : ℝ) := exp x / (1+exp x)
def bell (x : ℝ) := step x * (1-step x)
def soft (x : ℝ) := log (1+exp x)

theorem step_pos (x : ℝ) : 0 < step x := by unfold step; positivity

theorem step_lt (x : ℝ) : step x < 1 := by
  rw [step,div_lt_one (by positivity)]
  linarith

theorem step_bound (x : ℝ) : step x ≤ exp x := by
  unfold step
  exact div_le_self (exp_pos x).le (le_add_of_nonneg_right (exp_pos x).le)

theorem step_flip (x : ℝ) : step (-x) = 1-step x := by
  rw [step,exp_neg,step]
  have he := exp_pos x
  field_simp
  ring

theorem bell_even (x : ℝ) : bell (-x) = bell x := by
  rw [bell,bell,step_flip]
  ring

theorem bell_pos (x : ℝ) : 0 < bell x :=
  mul_pos (step_pos _) (sub_pos.mpr (step_lt _))

theorem bell_low (x : ℝ) : bell x ≤ step x :=
  mul_le_of_le_one_right (step_pos _).le (sub_le_self _ (step_pos _).le)

theorem soft_pos (x : ℝ) : 0 < soft x :=
  log_pos (lt_add_of_pos_right _ (exp_pos _))

theorem soft_le (x : ℝ) : soft x ≤ exp x := by
  have h := log_le_sub_one_of_pos (show 0 < 1+exp x by positivity)
  simpa only [soft,add_sub_cancel_left] using h

theorem soft_flip (x : ℝ) : soft x = x + soft (-x) := by
  rw [soft,soft,show 1+exp x = exp x * (1+exp (-x)) by
    rw [mul_add,mul_one,← exp_add,add_neg_cancel,exp_zero,add_comm]]
  rw [log_mul (by positivity) (by positivity),log_exp]

theorem soft_deriv (x : ℝ) : HasDerivAt soft (step x) x := by
  have ht := ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  exact ht

theorem step_deriv (x : ℝ) : HasDerivAt step (bell x) x := by
  have ht := (Real.hasDerivAt_exp x).fun_div ((Real.hasDerivAt_exp x).const_add 1)
    (by positivity)
  change HasDerivAt (fun t => exp t / (1+exp t)) (bell x) x
  convert ht using 1
  unfold bell step
  field_simp

theorem bell_deriv (x : ℝ) : HasDerivAt bell (bell x * (1-2*step x)) x := by
  have ht := (step_deriv x).fun_mul ((step_deriv x).const_sub 1)
  change HasDerivAt (fun t => step t * (1-step t)) _ x
  convert ht using 1
  ring

theorem step_mono : Monotone step :=
  monotone_of_hasDerivAt_nonneg step_deriv (fun x => (bell_pos x).le)

theorem bell_dist (x y : ℝ) : |bell x - bell y| ≤ |step x - step y| := by
  have he : bell x - bell y = (step x - step y) * (1-step x-step y) := by
    unfold bell
    ring
  rw [he,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ?_)
  constructor <;> linarith only [step_pos x,step_lt x,step_pos y,step_lt y]

theorem step_tail (hx : 0 ≤ x) : x * step (-x) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left (step_bound _) hx).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
  linarith only [add_one_le_exp x]

end Exciton.Solis
