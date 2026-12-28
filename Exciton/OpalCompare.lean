module

public import Exciton.OpalRaise

/-! Pointwise comparison after integrating one orthogonal block. -/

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

theorem Comparison.pass (h₀ : Comparison W P U V h α τ η K q)
    (hu : ∀ x, glint l f U x ≠ 0) (hs : 7*α ≤ 5*β) :
    Comparison W P (glint l f U) (glint l f V) (examine l f h) β τ (4/5*η)
      (raise η K q) q := by
  have h₁ := h₀.signal.pass e hu hs
  have h₂ := h₀.real.pass e hs
  have hn := h₀.signal.nn
  have hk := h₀.nn
  have hw : q = 0 ∨ examine l f h = fun _ => 1 := by
    rcases h₀.which with hh|hh
    · exact Or.inl hh
    exact Or.inr (by rw [hh]; exact funext fun x => (e.mean x).fixed 1)
  refine ⟨h₁,h₂,by unfold raise; positivity,hw,fun x => ?_⟩
  let c := glint l f V x / glint l f U x
  have hc : glint l f V x = c*glint l f U x := (div_mul_cancel₀ _ (hu x)).symm
  have hv := h₀.signal.estimate e h₀.real hk h₀.bound x (hu x) hc
  have hd : ‖q‖ = ‖q‖ * examine l f h x := by rcases hw with ha|ha <;> simp [ha]
  rw [residual,hc,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (ratio_scalar hn h₀.signal.small hk (h₂.pos x) hd hv)
    (norm_nonneg _)

end Exciton.Glaze
