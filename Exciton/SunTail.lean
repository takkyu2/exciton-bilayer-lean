module

public import Exciton.SolarFine

/-! Terms outside the two nearest endpoints, divided by the full interior sum. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem Fine.short (q : Fine R h n d x) (hm : 0 < m) (hm' : m < n) :
    coeff R h n m ≤ exp (-d-(min (m*h) (period R-m*h))^2/64) := by
  rcases le_total ((m:ℝ)*h) (period R/2) with he|he
  · rw [min_eq_left (by linarith)]
    exact q.half hm hm'.le he
  have hi : ((n-m:ℕ):ℝ)*h = period R-m*h := by
    rw [Nat.cast_sub hm'.le,sub_mul,q.length]
  rw [min_eq_right (by linarith),← q.coeff_flip hm'.le,← hi]
  exact q.half (by omega) (by omega) (by linarith)

theorem Fine.light (q : Fine R h n d x) (hm : 0 < m) (hm' : m < n) :
    coeff R h n m ≤ exp (-d) :=
  (q.short hm hm').trans (exp_le_exp.mpr (sub_le_self _ (by positivity)))

theorem Mesh.score_pos (q : Mesh R h n) (y : ℝ) : 0 ≤ score R h n y := by
  have hp : 0 < (n:ℝ)*h := q.length.trans_gt (period_pos q.pos)
  exact sum_nonneg fun _ _ => (soft_pos _).le

def tailArg (R h : ℝ) (m k : ℕ) := m*h + k*period R

def part (R h : ℝ) (n m k : ℕ) (y : ℝ) :=
  let s := tailArg R h m k
  coeff R h n m * exp (-(s^2)/2-s*y-score R h n y)

def partD (R h : ℝ) (n m k : ℕ) (y : ℝ) :=
  part R h n m k y * (-(tailArg R h m k)-advance R h n y)

def partH (R h : ℝ) (n m k : ℕ) (y : ℝ) :=
  part R h n m k y * ((-(tailArg R h m k)-advance R h n y)^2-sweep R h n y)

theorem part_pos (R h : ℝ) (n m k : ℕ) (y : ℝ) : 0 ≤ part R h n m k y :=
  mul_nonneg (coeff_nn ..) (exp_pos _).le

theorem part_deriv (R h : ℝ) (n m k : ℕ) (y : ℝ) :
    HasDerivAt (part R h n m k) (partD R h n m k y) y := by
  let s := tailArg R h m k
  have ht := ((((hasDerivAt_id' y).const_mul s).const_sub (-(s^2)/2)).fun_sub
    (score_deriv R h n y)).exp.const_mul (coeff R h n m)
  convert ht using 1
  · rfl
  unfold partD part
  dsimp [s]
  ring

theorem partD_deriv (R h : ℝ) (n m k : ℕ) (y : ℝ) :
    HasDerivAt (partD R h n m k) (partH R h n m k y) y := by
  have ht := (part_deriv R h n m k y).fun_mul
    ((advance_deriv R h n y).const_sub (-tailArg R h m k))
  convert ht using 1
  · rfl
  unfold partH partD
  ring

@[fun_prop] theorem part_cont (R h : ℝ) (n m k : ℕ) : Continuous (part R h n m k) :=
  continuous_iff_continuousAt.mpr fun _ => (part_deriv ..).continuousAt

@[fun_prop] theorem partH_cont (R h : ℝ) (n m k : ℕ) : Continuous (partH R h n m k) := by
  unfold partH
  fun_prop

end Exciton.Solis
