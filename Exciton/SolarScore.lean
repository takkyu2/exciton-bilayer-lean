module

public import Exciton.SolarSmooth
public import Exciton.SolarRule

/-! A finite product with uniformly controlled logarithmic curvature across an entire period. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def score (R h : ℝ) (n : ℕ) (y : ℝ) := ∑ i : Fin n, soft (h*(y-node R h i.val))

def advance (R h : ℝ) (n : ℕ) (y : ℝ) := ∑ i : Fin n, h*roll h y (node R h i.val)

def sweep (R h : ℝ) (n : ℕ) (y : ℝ) := ∑ i : Fin n, h*bump h y (node R h i.val)

theorem score_deriv (R h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (score R h n) (advance R h n x) x := by
  unfold score advance
  refine HasDerivAt.fun_sum fun i _ => ?_
  have ht := (soft_deriv (h*(x-node R h i.val))).comp x
    (((hasDerivAt_id' x).sub_const (node R h i.val)).const_mul h)
  rw [mul_one,mul_comm] at ht
  exact ht

theorem advance_deriv (R h : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (advance R h n) (sweep R h n x) x := by
  unfold advance sweep
  refine HasDerivAt.fun_sum fun i _ => ?_
  have ht := ((step_deriv (h*(x-node R h i.val))).comp x
    (((hasDerivAt_id' x).sub_const (node R h i.val)).const_mul h)).const_mul h
  rw [mul_one,mul_comm (bell _)] at ht
  exact ht

@[fun_prop] theorem advance_cont (R h : ℝ) (n : ℕ) : Continuous (advance R h n) :=
  continuous_iff_continuousAt.mpr fun _ => (advance_deriv ..).continuousAt

@[fun_prop] theorem sweep_cont (R h : ℝ) (n : ℕ) : Continuous (sweep R h n) := by
  unfold sweep bump
  fun_prop

theorem Mesh.curve (q : Mesh R h n) (hy : y ∈ Set.Icc 0 (period R)) :
    |sweep R h n y-density R y| ≤ h^2 + 2/(h*R) :=
  (abs_sub_le _ _ _).trans (add_le_add (q.rule y) (blur q.pos q.step hy))

theorem Mesh.speed (q : Mesh R h n) (y : ℝ) :
    advance R h n y ∈ Set.Icc 0 (period R) := by
  constructor
  · exact sum_nonneg fun _ _ => mul_nonneg q.step.le (step_pos _).le
  refine (sum_le_sum (g:=fun _ => h) fun _ _ =>
    mul_le_of_le_one_right q.step.le (step_lt _).le).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q.length]

theorem Mesh.bend (q : Mesh R h n) (y : ℝ) :
    sweep R h n y ∈ Set.Icc 0 (period R * h) := by
  have hx : sweep R h n y ≤ h*advance R h n y := by
    rw [sweep,advance,mul_sum]
    exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (bell_low _) q.step.le) q.step.le
  exact ⟨sum_nonneg fun _ _ => mul_nonneg q.step.le
    (mul_nonneg q.step.le (bell_pos _).le),
    hx.trans ((mul_le_mul_of_nonneg_left (q.speed y).2 q.step.le).trans (mul_comm ..).le)⟩

end Exciton.Solis
