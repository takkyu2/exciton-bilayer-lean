module

public import Exciton.OpalLower

/-! Compare two charged signals by subtracting an arbitrary constant multiple. -/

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

def residual (U V : E → ℂ) (q : ℂ) (z : E) := V z-q*U z

structure Relative (W : E →ₗ[ℝ] E) (P U V : E → ℂ) (α τ η : ℝ) : Prop where
  base : Beam W P U α τ
  tone : Toned V
  nn : 0 ≤ η
  small : η ≤ 1/1000
  mixed : ∀ q y x, ‖rest (residual U V q) (P y) y x‖ ≤
    (τ*‖residual U V q x‖+η*‖V x‖)*α*‖W y‖

theorem Relative.traced (h : Relative W P U V α τ η) (q : ℂ) : Toned (residual U V q) :=
  h.tone.sub (h.base.tone.mul _)

theorem Mean.residual (h : Mean φ) (hu : Quiet U) (hv : Quiet V) (q : ℂ) :
    tint φ (Glaze.residual U V q) = tint φ V - q*tint φ U := by
  unfold Glaze.residual
  rw [h.tint_sub hv ((Quiet.solid _).product hu),h.tint_mul _ hu]

theorem rest_residual (hu : Toned U) (hv : Toned V) (k q : ℂ) (y x : E) :
    rest (residual U V k) q y x = rest V q y x - k*rest U q y x := by
  unfold residual rest
  rw [hv.pulse_sub (hu.mul k),hu.pulse_mul k]
  ring

theorem Relative.on_block (h : Relative W P U V α τ η) (b₀ : Crest W P l α τ) (q : ℂ)
    (y : E) (hy : cov l y = y) (x : E) :
    ‖pulse (residual U V q) y x‖ ≤ (9*τ*‖residual U V q x‖+8*η*‖V x‖)*‖y‖ := by
  let R := residual U V q
  have ht := b₀.tiny
  have hn := h.nn
  have he : ‖pulse R y x‖ ≤ ‖rest R (P y) y x‖ + ‖P y*R x‖ := by
    refine (le_of_eq ?_).trans (norm_add_le ..)
    rw [rest,sub_add_cancel]
  rw [norm_mul] at he
  have hh := mul_le_mul_of_nonneg_right (b₀.upper y hy)
    (show 0 ≤ τ*‖R x‖+η*‖V x‖ by positivity)
  dsimp only [R] at *
  linarith only [he,h.mixed q y x,hh,
    mul_le_mul_of_nonneg_right (b₀.tone y hy) (norm_nonneg (residual U V q x))]

end Exciton.Glaze
