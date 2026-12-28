module

public import Exciton.OpalLight

/-! The total cost of a relative comparison is bounded independently of the number of blocks. -/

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

variable [FiniteDimensional ℝ E] (t₀ : Process W P τ f l α γ n₀)
include t₀

theorem Process.compare (h₀ : Comparison W P U V h α τ η K q)
    (hd : 0 < d) (hu : ∀ x, d ≤ ‖U x‖) (x : E) :
    ‖residual (glint l f U) (glint l f V) q x‖ ≤
      (K+1000*η*(K+‖q‖))*examine l f h x*‖glint l f U x‖ := by
  suffices (∃ ε J, Comparison W P (glint l f U) (glint l f V) (examine l f h) γ τ ε J q ∧
      J+1000*ε*(J+‖q‖) ≤ K+1000*η*(K+‖q‖)) by
    obtain ⟨ε,J,hh,he⟩ := this
    have hn := hh.nn
    have ht := hh.signal.nn
    have hj : J ≤ K+1000*η*(K+‖q‖) :=
      (le_add_of_nonneg_right (by positivity)).trans he
    exact (hh.bound x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hj (hh.real.pos x)) (norm_nonneg _))
  induction t₀ generalizing U V h η K d with
  | stop => exact ⟨_,_,h₀,le_rfl⟩
  | @step f l m α β γ n e hl hc hs _ ih =>
    obtain ⟨_,_,_,he⟩ := e.lantern hl hc
    have hn := upkeep_pos
    have ht : ∀ z, d/upkeep ≤ ‖glint l f U z‖ := by
      intro z
      rw [div_le_iff₀ hn,mul_comm]
      exact ((he.mean z).lower h₀.signal.base.tone.quiet hu).trans (he.rms h₀.signal.base z)
    obtain ⟨ε,J,hj,hk⟩ := ih (h₀.pass he
      (fun z => norm_pos_iff.mp ((div_pos hd hn).trans_le (ht z))) hs) (div_pos hd hn) ht
    rw [glint_append,glint_append,examine_append]
    exact ⟨ε,J,hj,hk.trans (raise_budget h₀.signal.nn h₀.signal.small h₀.nn q)⟩

end Exciton.Glaze
