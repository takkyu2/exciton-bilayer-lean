module

public import Exciton.OpalRest

/-! Bounds for a linear phase and a slowly varying amplitude on one block. -/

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

structure Crest (W : E →ₗ[ℝ] E) (P : E → ℂ) (l : List E) (α τ : ℝ) : Prop where
  pos : 0 < α
  tiny : 0 ≤ τ
  low : τ ≤ 1/1000000
  upper : ∀ y, cov l y = y → α*‖W y‖ ≤ 8*‖y‖
  lower : ∀ y, cov l y = y → ∀ z, |dot y z| ≤ 8*α*‖W z‖*‖y‖
  tone : ∀ y, cov l y = y → ‖P y‖ ≤ τ*‖y‖

structure Beam (W : E →ₗ[ℝ] E) (P U : E → ℂ) (α τ : ℝ) : Prop where
  tone : Toned U
  move : ∀ y x, ‖rest U (P y) y x‖ ≤ τ*α*‖W y‖*‖U x‖

theorem Beam.on_block (hu : Beam W P U α τ) (b₀ : Crest W P l α τ)
    (y : E) (hy : cov l y = y) (x : E) :
    ‖pulse U y x‖ ≤ 9*τ*‖U x‖*‖y‖ := by
  have ht := b₀.tiny
  have he : ‖pulse U y x‖ ≤ ‖rest U (P y) y x‖ + ‖P y*U x‖ := by
    refine (le_of_eq ?_).trans (norm_add_le ..)
    rw [rest,sub_add_cancel]
  rw [norm_mul] at he
  linarith only [he,hu.move y x,
    mul_le_mul_of_nonneg_right (b₀.tone y hy) (norm_nonneg (U x)),
    mul_le_mul_of_nonneg_right (b₀.upper y hy) (show 0 ≤ τ*‖U x‖ by positivity)]

variable [FiniteDimensional ℝ E] (e : Tray l f g H D) (b₀ : Crest W P l α τ)
include e b₀

theorem Beam.variation (hu : Beam W P U α τ) (x : E) :
    let φ := survey l f x
    rms φ (centre φ U) ≤ 2*(9*τ)*rms φ U :=
  e.sigma hu.tone hu.tone.quiet (mul_nonneg (by norm_num) b₀.tiny) (hu.on_block b₀) x

theorem Beam.spread (hu : Beam W P U α τ) (x : E) :
    let φ := survey l f x
    (1-324*τ^2)*rms φ U ≤ ‖glint l f U x‖ ∧ rms φ U ≤ (1+648*τ^2)*‖glint l f U x‖ := by
  intro φ
  rw [show 324*τ^2 = 4*(9*τ)^2 by ring,show 648*τ^2 = 8*(9*τ)^2 by ring]
  exact (e.mean x).spread hu.tone.quiet (by linarith only [b₀.low]) (hu.variation e b₀ x)

end Exciton.Glaze
