module

public import Exciton.OpalBalance

/-! Improve the mixed derivative bound along a sequence of growing scales. -/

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

theorem Relative.near (h : Relative W P U V α τ η) (x : E) (hu : glint l f U x ≠ 0)
    (hq : glint l f V x = q*glint l f U x) (y : E) :
    ‖rest (glint l f V) (P y) y x - q*rest (glint l f U) (P y) y x‖ ≤
      (11/10)*η*α*‖W y‖*‖glint l f V x‖ := by
  let φ := survey l f x
  have hn := h.nn
  have ha := e.pos
  have hh : ∀ z, glint l f (residual U V q) z =
      residual (glint l f U) (glint l f V) q z :=
    fun z => (e.mean z).residual h.base.tone.quiet h.tone.quiet q
  have h₁ : tint φ (residual U V q) = 0 := (hh x).trans (sub_eq_zero.mpr hq)
  have hw := h.balance e x h₁ y
  rw [funext hh,rest_residual (e.toned h.base.tone) (e.toned h.tone)] at hw
  have hr := e.residual_bound h x h₁
  have hc := mul_le_mul_of_nonneg_right e.low (rms_nn φ (residual U V q))
  have hv := h.rms_est e x hu
  have hx := show 0 ≤ α * ‖W y‖ by positivity
  linarith only [hw,mul_le_mul_of_nonneg_right hr hx,mul_le_mul_of_nonneg_right hc hx,
    mul_le_mul_of_nonneg_right hv (mul_nonneg hn hx),
    mul_nonneg (mul_nonneg hn hx) (norm_nonneg (glint l f V x))]

end Exciton.Glaze
