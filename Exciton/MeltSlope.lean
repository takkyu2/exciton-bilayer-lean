module

public import Exciton.Disk

/-! Two analytic divided differences with the radius scaled by a volume bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter Topology
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E} {m : ℕ}
    {U β b C d t s u v r : ℝ} {z : ℂ} {A B : E → ℝ}

open Metric

theorem linear_error {f : ℂ → ℂ} (hd : Differentiable ℂ f) (hp : 0 < C)
    (hb : ∀ w, ‖w‖ ≤ 1/C → ‖f w‖ ≤ 3*C*d) (hz : ‖z‖ < 1/C) :
    ‖f z - f 0 - z*deriv f 0‖ ≤ 12*C^3*d*‖z‖^2 := by
  have hr : 0 < 1/C := by positivity
  have h₁ : Set.MapsTo f (ball (0:ℂ) (1/C)) (closedBall (f 0) (6*C*d)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith [hb w (mem_ball_zero_iff.mp hw).le,hb 0 (by rw [norm_zero]; exact hr.le)])
  have hs (w : ℂ) (hw : w ∈ ball (0:ℂ) (1/C)) : ‖dslope f 0 w‖ ≤ 6*C^2*d := by
    apply (Complex.norm_dslope_le_div_of_mapsTo_ball hd.differentiableOn h₁ hw).trans_eq
    field_simp
  have h₂ : Set.MapsTo (dslope f 0) (ball (0:ℂ) (1/C))
      (closedBall (dslope f 0 0) (12*C^2*d)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith [hs w hw,hs 0 (mem_ball_self hr)])
  have hd' : DifferentiableOn ℂ (dslope f 0) (ball 0 (1/C)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hd.differentiableOn
  have hl : ‖dslope (dslope f 0) 0 z‖ ≤ 12*C^3*d :=
    (Complex.norm_dslope_le_div_of_mapsTo_ball hd' h₂ (mem_ball_zero_iff.mpr hz)).trans_eq (by field_simp)
  have hx : f z - f 0 - z*deriv f 0 = z^2 * dslope (dslope f 0) 0 z := by
    have ha := sub_smul_dslope f 0 z
    have hq := sub_smul_dslope (dslope f 0) 0 z
    simp only [sub_zero,smul_eq_mul,dslope_same] at ha hq
    rw [sq,mul_assoc,hq,mul_sub,ha]
  rw [hx,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

end Exciton.Weak
