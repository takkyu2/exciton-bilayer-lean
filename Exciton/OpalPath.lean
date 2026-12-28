module

public import Exciton.OpalCompare

/-! Successive full blocks as a single normalized expectation. -/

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

theorem examine_append (l m : List E) (f r : E → ℝ) :
    examine (l++m) f r = examine m (sweep l f) (examine l f r) := by
  induction l generalizing f r with
  | nil => rfl
  | cons a l ih => exact ih _ _

theorem glint_append (l m : List E) (f : E → ℝ) (U : E → ℂ) :
    glint (l++m) f U = glint m (sweep l f) (glint l f U) := by
  funext x
  simp only [glint,tint,survey,examine_append]

theorem glint_nil (f : E → ℝ) (U : E → ℂ) : glint [] f U = U := rfl

structure Lit (W : E →ₗ[ℝ] E) (f : E → ℝ) : Prop where
  start : ∃ g H D, Jet f g H D ∧ D ≤ 1/16 ∧ Quiet g ∧
    ∀ x y, ‖W (H x y)‖ ≤ (1/12000)*‖W y‖

theorem Lit.lantern (e : Lit W f) (hl : Frame l) (hc : Crest W P l α τ) :
    ∃ g H D, Lantern W P l α τ f g H D := by
  obtain ⟨g,H,D,h₁,h₂,h₃,h₄⟩ := e.start
  exact ⟨g,H,D,⟨⟨hl,h₁,h₂,h₃⟩,hc,h₄⟩⟩

inductive Process (W : E →ₗ[ℝ] E) (P : E → ℂ) (τ : ℝ) :
    (E → ℝ) → List E → ℝ → ℝ → ℕ → Prop
  | stop {f : E → ℝ} {α : ℝ} (e : Lit W f) (ha : 0 < α) : Process W P τ f [] α α 0
  | step {f : E → ℝ} {l m : List E} {α β γ : ℝ} {n : ℕ} (e : Lit W f) (hl : Frame l) (hc : Crest W P l α τ)
      (hs : 7*α ≤ 5*β) (tail : Process W P τ (sweep l f) m β γ n) :
      Process W P τ f (l++m) α γ (n+1)

end Exciton.Glaze
