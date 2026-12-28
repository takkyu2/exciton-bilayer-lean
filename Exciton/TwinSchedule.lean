module

public import Exciton.TwinClear

/-! An orthogonal block schedule depends only on geometry. -/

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

inductive Schedule (W : E →ₗ[ℝ] E) (P : E → ℂ) (τ : ℝ) :
    List E → ℝ → ℝ → ℕ → Prop
  | stop {α : ℝ} (ha : 0 < α) : Schedule W P τ [] α α 0
  | step {l m : List E} {α β γ : ℝ} {n : ℕ} (hl : Frame l) (hc : Crest W P l α τ)
      (hs : 7*α ≤ 5*β) (tail : Schedule W P τ m β γ n) :
      Schedule W P τ (l++m) α γ (n+1)

theorem Schedule.process (h : Schedule W P τ l α γ n₀) (he : Shining W f l) :
    Process W P τ f l α γ n₀ := by
  induction h generalizing f with
  | stop ha => exact .stop (he [] _ rfl) ha
  | step hl hc hs _ ih => exact .step (he [] _ rfl) hl hc hs (ih he.tail)

theorem Schedule.amend {P' : E → ℂ} (h : Schedule W P τ l α γ n₀)
    (he : ∀ y, ‖P' y‖ ≤ ‖P y‖) : Schedule W P' τ l α γ n₀ := by
  induction h with
  | stop ha => exact .stop ha
  | step hl hc hs _ ih =>
    exact .step hl ⟨hc.pos,hc.tiny,hc.low,hc.upper,hc.lower,fun y hy => (he y).trans
      (hc.tone y hy)⟩ hs ih

theorem Schedule.join (h : Schedule W P τ l α β m₀) (h' : Schedule W P τ m β γ n₀) :
    Schedule W P τ (l++m) α γ (m₀+n₀) := by
  induction h with
  | stop => simpa using h'
  | @step l' m' α' β' γ' n' hl hc hs _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    exact .step hl hc hs (ih h')

end Exciton.Glaze
