module

public import Exciton.OpalCentered

/-! Compare the second moment and absolute mean of the disturbed signal. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable [FiniteDimensional ℝ E]

variable (e : Lantern W P l α τ f g H D)
include e

theorem Relative.rms_est (h : Relative W P U V α τ η) (x : E) (hq : glint l f U x ≠ 0) :
    rms (survey l f x) V ≤ (103/100)*‖glint l f V x‖ := by
  let φ := survey l f x
  let c := glint l f V x / glint l f U x
  have h₀ : Mean φ := e.mean x
  have hc : c*glint l f U x = glint l f V x := div_mul_cancel₀ _ hq
  have hq' : tint φ (residual U V c) = 0 := by
    rw [h₀.residual h.base.tone.quiet h.tone.quiet]
    exact sub_eq_zero.mpr hc.symm
  have hr : rms φ (residual U V c) ≤ (24/1000)*rms φ V :=
    (e.residual_bound h x hq').trans (mul_le_mul_of_nonneg_right
      (by linarith only [h.small]) (rms_nn ..))
  have hb := h₀.rms_add (h.traced c).quiet ((Quiet.solid c).product h.base.tone.quiet)
  rw [show (fun z => residual U V c z + c*U z) = V from funext fun z => sub_add_cancel _ _,
    h₀.rms_mul h.base.tone.quiet] at hb
  have hm := mul_le_mul_of_nonneg_left (e.rms h.base x) (norm_nonneg c)
  rw [mul_left_comm,← norm_mul,hc] at hm
  change ‖c‖ * rms φ U ≤ _ at hm
  change rms φ V ≤ _
  linarith only [hr,hb,hm,norm_nonneg (glint l f V x)]

end Exciton.Glaze
