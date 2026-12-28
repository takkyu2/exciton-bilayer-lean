module

public import Exciton.ReservoirOscillation

/-! The entire principal period has a quadratic loss, with explicit constants. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

namespace Data
variable (D : Data)

theorem drops (h : D.Adjacent t a) (ha : 0 ≤ a) (hu : |u| ≤ Real.pi) :
    ‖D.centeredExp t (u*Complex.I)‖ ≤ Real.exp (-(a^2*u^2/16)) := by
  obtain ⟨i,j,he,hi,hj⟩ := h
  have hh := D.gap_at t u i j
  rw [gap,he,mul_one] at hh
  have hx : a^2 * (u^2/8) ≤ 1-‖D.centeredExp t (u*Complex.I)‖^2 := by
    apply le_trans _ hh
    exact mul_le_mul (by rw [sq]; exact mul_le_mul hi hj ha (D.prob_pos ..).le)
      (by linarith [Cold.angle_sq hu]) (by positivity) (mul_nonneg (D.prob_pos ..).le (D.prob_pos ..).le)
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [sq (Real.exp _),← Real.exp_add]
  linarith [Real.add_one_le_exp (-(a^2*u^2/16) + -(a^2*u^2/16))]

def work (t u : ℝ) := Real.log (D.total (t+u)) - Real.log (D.total t) - u*D.mean t

theorem rate_work (t u : ℝ) : HasDerivAt (D.work t) (D.mean (t+u)-D.mean t) u := by
  have hh := ((D.rate_total (t+u)).comp u ((hasDerivAt_id' u).const_add t)).log
    (D.total_pos _).ne'
  have he := (hh.sub_const (Real.log (D.total t))).sub ((hasDerivAt_id' u).mul_const (D.mean t))
  simpa [Function.comp_def,work,(D.total_pos (t+u)).ne',mul_div_cancel_left₀] using! he

theorem mean_delta (h : D.Bounded r) (t u : ℝ) :
    ‖D.mean (t+u)-D.mean t‖ ≤ r^2*‖u‖ := by
  have he (x : ℝ) : ‖deriv D.mean x‖ ≤ r^2 := by
    rw [(D.rate_mean x).deriv,Real.norm_of_nonneg (D.var_nonneg _)]
    exact D.var_bound _ h
  have hh := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (D.rate_mean x).differentiableAt) (fun x _ => he x)
    (Set.mem_univ t) (Set.mem_univ (t+u))
  rwa [add_sub_cancel_left] at hh

theorem work_bound (h : D.Bounded r) (t u : ℝ) : D.work t u ≤ r^2*u^2 := by
  have he (x : ℝ) (hx : x ∈ Metric.closedBall 0 ‖u‖) :
      ‖deriv (D.work t) x‖ ≤ r^2*‖u‖ := by
    rw [(D.rate_work t x).deriv]
    exact (D.mean_delta h _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa [Metric.mem_closedBall] using hx) (sq_nonneg _))
  have hh := (convex_closedBall (0:ℝ) ‖u‖).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (D.rate_work t x).differentiableAt) he (Metric.mem_closedBall_self (norm_nonneg _))
    (show u ∈ Metric.closedBall 0 ‖u‖ by simp)
  rw [show D.work t 0 = 0 by simp [work],sub_zero,sub_zero,mul_assoc,← sq,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs] at hh
  exact (le_abs_self _).trans hh

end Data

end Reservoir

end Exciton
