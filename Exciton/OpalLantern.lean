module

public import Exciton.OpalBeam

/-! The derivative of the real potential fluctuates little inside one block. -/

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

structure Lantern (W : E →ₗ[ℝ] E) (P : E → ℂ) (l : List E) (α τ : ℝ)
    (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (D : ℝ) : Prop
    extends Tray l f g H D, Crest W P l α τ where
  uniform : ∀ x y, ‖W (H x y)‖ ≤ (1/12000)*‖W y‖

variable (e : Lantern W P l α τ f g H D)
include e

theorem Lantern.shift (y x : E) :
    let φ := survey l f x
    rms φ (centre φ (Glaze.scent g y)) ≤ (1/750)*α*‖W y‖ := by
  intro φ
  have hp := e.pos
  have he : ∀ z, cov l z = z → ∀ w,
      ‖pulse (Glaze.scent g y) z w‖ ≤ (1/1500)*α*‖W y‖*‖(1:ℂ)‖*‖z‖ := by
    intro z hz w
    unfold Glaze.scent
    rw [(e.scent y).pulse_complex,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one]
    apply (e.lower z hz (H w y)).trans
    have hh := mul_le_mul_of_nonneg_left (e.uniform w y) (show 0 ≤ 8*α*‖z‖ by positivity)
    linarith only [hh]
  have hs := e.sigma (U:=Glaze.scent g y) (e.scent y).complex (Quiet.solid 1)
    (by positivity : 0 ≤ (1/1500)*α*‖W y‖) he x
  rw [(e.mean x).rms_const,norm_one] at hs
  dsimp [φ]
  linarith only [hs]

omit e [FiniteDimensional ℝ E] in
theorem beam_small (hτ : 0 ≤ τ) (ht : τ ≤ 1/1000000) : 648*τ^2 ≤ 1/1000000000 := by
  linarith only [pow_le_pow_left₀ hτ ht 2]

theorem Lantern.pass (hu : Beam W P U α τ) (hs : 6*α ≤ 5*β) :
    Beam W P (glint l f U) β τ := by
  have hp := e.pos
  have ht := e.tiny
  refine ⟨e.toned hu.tone,fun y x => ?_⟩
  have h := e.rest_bound hu.tone (by positivity) (P y) y x (hu.move y)
  have hh := mul_le_mul (hu.variation e.toTray e.toCrest x) (e.shift y x)
    (rms_nn ..) (by exact mul_nonneg (by positivity) (rms_nn ..))
  have hk := (hu.spread e.toTray e.toCrest x).2
  have hb : rms (survey l f x) U ≤ (101/100)*‖glint l f U x‖ := by
    linarith only [hk,mul_le_mul_of_nonneg_right (beam_small ht e.low) (norm_nonneg (glint l f U x)),
      norm_nonneg (glint l f U x)]
  linarith only [h,hh,mul_le_mul_of_nonneg_left hb (show 0 ≤ τ*α*‖W y‖ by positivity),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ τ*‖W y‖*‖glint l f U x‖ by positivity),
    show 0 ≤ τ*α*‖W y‖*‖glint l f U x‖ by positivity]

end Exciton.Glaze
