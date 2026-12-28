module

public import Exciton.SolarArea
public import Exciton.SolarCuts

/-! Quantile quadrature with total error bounded by a single step of the mesh squared. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}

open intervalIntegral


theorem roll_order (hh : 0 < h) (hab : a ≤ b) (y : ℝ) :
    roll h y b ≤ roll h y a :=
  step_mono (mul_le_mul_of_nonneg_left (sub_le_sub_left hab _) hh.le)

theorem bump_var (hh : 0 < h) (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (y : ℝ) :
    |bump h y x - bump h y t| ≤ h * (roll h y a - roll h y b) := by
  rw [bump,bump,← mul_sub,abs_mul,abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ((bell_dist _ _).trans ?_) hh.le
  change |roll h y x - roll h y t| ≤ _
  exact abs_le.mpr ⟨by linarith only [roll_order hh hx.2 y,roll_order hh ht.1 y],
    sub_le_sub (roll_order hh hx.1 y) (roll_order hh ht.2 y)⟩

theorem bump_cell (hR : 0 < R) (hh : 0 < h) (hx : x ∈ Set.Icc a b)
    (ha : mass R b - mass R a = h) (y : ℝ) :
    |h*bump h y x - (∫ t in a..b, bump h y t * density R t)| ≤
      h^2 * (roll h y a - roll h y b) := by
  have he : (∫ t in a..b, density R t) = h :=
    (area a b (den_cont _) (mass_deriv hR)).trans ha
  have hn : h*bump h y x = ∫ t in a..b, bump h y x * density R t := by
    rw [intervalIntegral.integral_const_mul,he,mul_comm]
  rw [hn,← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)]
  refine (area_le (g:=fun t => h*(roll h y a-roll h y b) * density R t)
    (hx.1.trans hx.2) (by fun_prop) (by fun_prop) (fun t ht => ?_)).trans ?_
  · rw [← sub_mul,abs_mul,abs_of_nonneg (den_nn _ _)]
    exact mul_le_mul_of_nonneg_right (bump_var hh hx ht y) (den_nn ..)
  rw [intervalIntegral.integral_const_mul,he]
  exact le_of_eq (by ring)

theorem Mesh.rule (q : Mesh R h n) (y : ℝ) :
    |(∑ i : Fin n, h*bump h y (node R h i.val)) -
      (∫ t in (0:ℝ)..period R, bump h y t * density R t)| ≤ h^2 := by
  let A := cut R h
  let f := fun t => bump h y t * density R t
  have ht := sum_integral_adjacent_intervals (n:=n) (f:=f) (μ:=volume) (a:=A)
    (fun _ _ => Continuous.intervalIntegrable (by unfold f; fun_prop) _ _)
  simp only [A,q.start,q.stop] at ht
  rw [Fin.sum_univ_eq_sum_range (fun i => h*bump h y (node R h i)),← ht,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun i =>
    h^2 * (roll h y (cut R h i)-roll h y (cut R h (i+1)))) fun i hi => ?_).trans ?_)
  · have hv := mem_range.mp hi
    apply bump_cell q.pos q.step (q.locates i hv)
    rw [q.cut_mass i hv.le,q.cut_mass (i+1) hv,Nat.cast_add,Nat.cast_one]
    ring
  rw [← mul_sum,sum_range_sub' (fun i => roll h y (cut R h i))]
  exact mul_le_of_le_one_right (sq_nonneg _) ((sub_le_self _ (step_pos _).le).trans
    (step_lt _).le)

end Exciton.Solis
