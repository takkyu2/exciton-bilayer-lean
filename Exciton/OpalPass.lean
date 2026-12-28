module

public import Exciton.OpalNear

/-! Propagate a relative derivative at four fifths of its previous size. -/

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

theorem Relative.pass (h : Relative W P U V α τ η) (hu : ∀ x, glint l f U x ≠ 0)
    (hs : 7*α ≤ 5*β) :
    Relative W P (glint l f U) (glint l f V) β τ (4/5*η) := by
  have ht := e.tiny
  have hn := h.nn
  have ha := e.pos
  have hb := e.pass (β:=β) h.base (by linarith only [hs,ha])
  refine ⟨hb,e.toned h.tone,by positivity,by linarith only [h.small],fun q y x => ?_⟩
  let c := glint l f V x / glint l f U x
  have hc : glint l f V x = c*glint l f U x := (div_mul_cancel₀ _ (hu x)).symm
  have hh := h.near e x (hu x) hc y
  let u := rest (glint l f U) (P y) y x
  let v := rest (glint l f V) (P y) y x
  have hv : ‖v-q*u‖ ≤ ‖v-c*u‖ + ‖c-q‖*‖u‖ := by
    rw [← norm_mul]
    refine (le_of_eq ?_).trans (norm_add_le ..)
    congr 1
    ring
  rw [rest_residual hb.tone (e.toned h.tone),residual,
    show glint l f V x - q*glint l f U x = (c-q)*glint l f U x by rw [hc,sub_mul],norm_mul]
  change ‖v-q*u‖ ≤ _
  apply hv.trans
  dsimp only [u,v]
  linarith only [hh,mul_le_mul_of_nonneg_left (hb.move y x) (norm_nonneg (c-q)),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ η*‖W y‖*‖glint l f V x‖ by positivity),
    show 0 ≤ η*α*‖W y‖*‖glint l f V x‖ by positivity]

end Exciton.Glaze
