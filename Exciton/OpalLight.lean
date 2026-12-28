module

public import Exciton.OpalPath

/-! Bounds for the entire sequence, retaining the phase at arbitrary backgrounds. -/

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

def upkeep : ℝ := 1+1/1000000000

theorem upkeep_one : 1 ≤ upkeep := by norm_num [upkeep]

theorem upkeep_pos : 0 < upkeep := zero_lt_one.trans_le upkeep_one

variable [FiniteDimensional ℝ E] (t₀ : Process W P τ f l α γ n₀)
include t₀

theorem Process.light (h : Beam W P U α τ) (hk : 0 < K) (hu : ∀ x, K ≤ ‖U x‖)
    (hd : ∀ x, ‖U x‖ ≤ d) :
    Beam W P (glint l f U) γ τ ∧
    ∀ x, K ≤ upkeep^n₀ * ‖glint l f U x‖ ∧ ‖glint l f U x‖ ≤ d := by
  induction t₀ generalizing U K with
  | stop => exact ⟨h,fun x => ⟨by simpa [glint_nil] using hu x,hd x⟩⟩
  | @step f l m α β γ n e hl hc hs _ ih =>
    obtain ⟨_,_,_,he⟩ := e.lantern hl hc
    have hn := upkeep_pos
    have ht : ∀ x, K/upkeep ≤ ‖glint l f U x‖ := by
      intro x
      rw [div_le_iff₀ hn,mul_comm]
      exact ((he.mean x).lower h.tone.quiet hu).trans (he.rms h x)
    rw [glint_append]
    obtain ⟨hh,hb⟩ := ih (he.pass (β:=β) h (by linarith only [hs,he.pos])) (div_pos hk hn)
      ht (fun x => (he.mean x).upper h.tone.quiet hd)
    refine ⟨hh,fun x => ⟨?_,(hb x).2⟩⟩
    rw [pow_succ]
    linarith only [(div_le_iff₀ hn).mp (hb x).1]

end Exciton.Glaze
