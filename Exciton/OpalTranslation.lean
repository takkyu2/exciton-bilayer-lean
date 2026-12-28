module

public import Exciton.OpalReweight

/-! The changed real density and the charged numerator share one normalizing factor. -/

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

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable [FiniteDimensional ℝ E]

theorem Tray.change_blank (h : Tray l f g H D) (w : E) :
    examine l f (changeOf f w) = changeOf (sweep l f) w := by
  have he : examine l f (fun _ => 1) = fun _ => 1 := funext fun x => (h.mean x).fixed 1
  simpa only [he,mul_one] using h.change_read w (fun _ => 1)

theorem Tray.change_signal (h : Tray l f g H D) (w : E) (U : E → ℂ) :
    glint l f (shiftedCost f w U) = shiftedCost (sweep l f) w (glint l f U) := by
  funext x
  apply Complex.ext <;> simp only [glint,tint,survey,shiftedCost,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  · exact congrFun (h.change_read w (fun x => (U x).re)) x
  exact congrFun (h.change_read w (fun x => (U x).im)) x

theorem Process.change_both (t₀ : Process W P τ f l α γ n₀) (w : E) (U : E → ℂ) :
    examine l f (changeOf f w) = changeOf (sweep l f) w ∧
    glint l f (shiftedCost f w U) = shiftedCost (sweep l f) w (glint l f U) := by
  induction t₀ generalizing U with
  | stop => exact ⟨rfl,rfl⟩
  | step e hl hc _ _ ih =>
    obtain ⟨_,_,_,he⟩ := e.lantern hl hc
    rw [examine_append,he.change_blank,glint_append,he.change_signal,glint_append,sweep_append]
    exact ih _

end Exciton.Glaze
