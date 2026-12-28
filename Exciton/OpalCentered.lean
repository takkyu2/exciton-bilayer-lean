module

public import Exciton.OpalRelative

/-! A centered residual is small in the second moment even when the mean itself is small. -/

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

theorem Lantern.residual_sq (h : Relative W P U V α τ η) (x : E)
    (hq : tint (survey l f x) (residual U V q) = 0) :
    let φ := survey l f x
    Glaze.rms φ (residual U V q)^2 ≤ 648*τ^2*Glaze.rms φ (residual U V q)^2 + 512*η^2*Glaze.rms φ V^2 := by
  intro φ
  let R := residual U V q
  have h₀ : Mean φ := e.mean x
  have hr : Quiet R := (h.traced q).quiet
  have hv := h.tone.quiet
  have hc := ((Quiet.fixed (9*τ)).prod hr.length).plus ((Quiet.fixed (8*η)).prod hv.length)
  have he := e.dev (h.traced q) hc (h.on_block e.toCrest q) x
  rw [h₀.variance hr,hq,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at he
  have ha := (Quiet.fixed (162*τ^2)).prod hr.length.square
  have hb := (Quiet.fixed (128*η^2)).prod hv.length.square
  have hh := h₀.mono hc.square (ha.plus hb)
    (fun z => by linarith only [sq_nonneg (9*τ*‖R z‖-8*η*‖V z‖)])
  rw [h₀.plus ha hb,h₀.scale _ hr.length.square,h₀.scale _ hv.length.square,
    ← h₀.rms_sq hr,← h₀.rms_sq hv] at hh
  change Glaze.rms φ R^2 ≤ 4*φ _ at he
  change Glaze.rms φ R^2 ≤ 648*τ^2*Glaze.rms φ R^2 + _
  linarith only [he,hh]

theorem Lantern.residual_bound (h : Relative W P U V α τ η) (x : E)
    (hq : tint (survey l f x) (residual U V q) = 0) :
    Glaze.rms (survey l f x) (residual U V q) ≤ 24*η*Glaze.rms (survey l f x) V := by
  have hn := h.nn
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (rms_nn ..))
  have hc := mul_le_mul_of_nonneg_right (beam_small e.tiny e.low)
    (sq_nonneg (Glaze.rms (survey l f x) (residual U V q)))
  linarith only [e.residual_sq h x hq,hc,sq_nonneg (Glaze.rms (survey l f x) (residual U V q))]

end Exciton.Glaze
