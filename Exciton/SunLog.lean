module

public import Exciton.SunJet
public import Exciton.SunWindow

/-! The logarithmic correction to the finite positive mixture and its curvature on an open period. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def correction (R h : ℝ) (n : ℕ) (y : ℝ) :=
  log (train R h n y) + cost R y

def loc (R h : ℝ) (n : ℕ) (y : ℝ) :=
  score R h n y - primitive R y + log (rest R h n y)

def locD (R h : ℝ) (n : ℕ) (y : ℝ) :=
  advance R h n y - mass R y + restD R h n y / rest R h n y

def locH (R h : ℝ) (n : ℕ) (y : ℝ) :=
  sweep R h n y - density R y +
    (restH R h n y / rest R h n y - (restD R h n y / rest R h n y)^2)

def error (R h d : ℝ) (n : ℕ) :=
  h^2 + 2/(h*R) + (2*toll R d n + (2*toll R d n)^2)

theorem rest_pos (R h : ℝ) (n : ℕ) (y : ℝ) : 0 < rest R h n y :=
  zero_lt_one.trans_le (rest_one ..)

theorem Fine.form (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    correction R h n y = loc R h n y := by
  rw [correction,q.window hy,bare,log_mul (exp_pos _).ne' (rest_pos ..).ne',log_exp,
    loc,primitive]
  ring

theorem Fine.loc2 (q : Fine R h n d x) (hy : y ∈ Solis.window R) :
    Second (loc R h n) (locD R h n) (locH R h n) y := by
  have h₁ : Second (score R h n) (advance R h n) (sweep R h n) y :=
    ⟨score_deriv ..,advance_deriv ..,(sweep_cont ..).continuousAt⟩
  have h₂ : Second (primitive R) (mass R) (density R) y :=
    ⟨primitive_deriv _,mass_deriv q.pos _,(den_cont ..).continuousAt⟩
  exact (h₁.sub h₂).add ((q.rest2 hy).log (rest_pos ..).ne')

theorem Fine.locH_le (q : Fine R h n d x) (hy : y ∈ Set.Icc 0 (period R)) :
    |locH R h n y| ≤ Solis.error R h d n := by
  have hw : y ∈ Solis.window R := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  have he (z : ℝ) : |z/rest R h n y| ≤ |z| := by
    rw [abs_div,abs_of_pos (rest_pos ..)]
    exact div_le_self (abs_nonneg _) (rest_one ..)
  refine (abs_add_le ..).trans (add_le_add (q.curve hy) ((abs_sub ..).trans
    (add_le_add ((he _).trans (q.restH_cost hw)) ?_)))
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((he _).trans (q.restD_cost hw)) 2

theorem train_pos (h : ℝ) (n : ℕ) (hL : 2 ≤ period R) (y : ℝ) : 0 < train R h n y :=
  add_pos_of_pos_of_nonneg (kernel_pos hL _) (sum_nonneg fun _ _ =>
    mul_nonneg (coeff_nn ..) (kernel_pos hL _).le)

theorem Mesh.even (q : Mesh R h n) (y : ℝ) :
    correction R h n (-y) = correction R h n y := by
  rw [correction,correction,q.train_even]
  simp only [cost,density,neg_div,Real.cos_neg]

theorem Mesh.periodic (q : Mesh R h n) :
    Function.Periodic (correction R h n) (period R) := by
  intro y
  rw [correction,correction,train_period R h n y,cost,cost,density,density,add_div,
    period,mul_div_cancel_right₀ _ q.pos.ne',cos_add_two_pi]

theorem Fine.exact (q : Fine R h n d x) (y : ℝ) :
    exp (-cost R y) = exp (-correction R h n y) * train R h n y := by
  rw [correction,neg_add,exp_add,exp_neg (log _),exp_log (train_pos h n q.period_two _),
    mul_comm _ (exp _),mul_assoc,inv_mul_cancel₀ (train_pos h n q.period_two _).ne',mul_one]

end Exciton.Solis
