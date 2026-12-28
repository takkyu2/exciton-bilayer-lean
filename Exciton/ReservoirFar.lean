module

public import Exciton.ReservoirDesign

/-! Uniform damping in the scaled outer strip. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem far (ht : |t| ≤ H) (hr : 1 ≤ width f t) (hx : |z.re| ≤ 1)
    (hy : |z.im| ≤ Real.pi*width f t) :
    ‖normalized D f t z‖ ≤ Real.exp ((K+L)*ratio L B H -
      penalty L B (H+1)/(2*L)*z.im^2) := by
  let R := width f t
  have hp : 0 < R := h.width_pos _
  have hl := h.L_pos
  have hv := h.volume
  have hk := h.K_ge
  have hs := penalty_pos hl B (H+1)
  have he : |t+(z/(R:ℂ)).re| ≤ H+1 := by
    apply (abs_add_le ..).trans
    refine add_le_add ht ?_
    rw [Complex.div_ofReal_re,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
    exact hx.trans hr
  have hi : |(z/(R:ℂ)).im| ≤ Real.pi := by
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hy
  apply (h.gaussian_cap he hi).trans
  rw [Real.exp_le_exp,Complex.div_ofReal_re,Complex.div_ofReal_im,div_pow,div_pow]
  have he₁ : V*((K+L)*(z.re^2/R^2)) ≤ (K+L)*ratio L B H := by
    rw [show V*((K+L)*(z.re^2/R^2)) = (K+L)*(V/R^2*z.re^2) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (h.volume_ratio ht)
    exact mul_le_of_le_one_right (by positivity) (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  have he₂ : penalty L B (H+1)/(2*L)*z.im^2 ≤ V*(penalty L B (H+1)*(z.im^2/R^2)) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hu : R^2 ≤ 2*L*V := h.width_upper _
    linarith [mul_le_mul_of_nonneg_left hu
      (show 0 ≤ penalty L B (H+1)*z.im^2 by positivity)]
  linarith

end Cell

end Reservoir

end Exciton
