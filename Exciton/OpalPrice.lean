module

public import Exciton.OpalDisplace

/-! Charge a displacement only for scales below its spatial extent. -/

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

theorem Process.price (t₀ : Process W P τ f l α γ n₀) (h₀ : Beam W P U α τ)
    (hw : DualBound W w (10*α*(7/5)^j₀)) (hd : 0 < d) (hu : ∀ x, d ≤ ‖U x‖)
    (hv : ∀ x, ‖U x‖ ≤ K*d) (x : E) :
    ‖glint l f U (x+w)‖ ≤ 2*(K*upkeep^j₀)*‖glint l f U x‖ := by
  have hp := upkeep_pos
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv x)) hd
  induction t₀ generalizing U j₀ K d with
  | stop =>
    rw [glint_nil]
    have hh : 1 ≤ upkeep^j₀ := one_le_pow₀ upkeep_one
    apply (hv _).trans
    apply mul_le_mul _ (hu x) hd.le (by positivity)
    linarith only [hk,mul_le_mul_of_nonneg_left hh hk]
  | @step f l m α β γ n e hl hc hs tail ih =>
    obtain ⟨_,_,_,he⟩ := e.lantern hl hc
    cases j₀ with
    | zero =>
      rw [pow_zero,mul_one] at hw ⊢
      exact (Process.step e hl hc hs tail).displace h₀ hw hk
        (fun z => (hv _).trans (mul_le_mul_of_nonneg_left (hu z) hk)) hd hu x
    | succ j =>
      have hw' : DualBound W w (10*β*(7/5)^j) := by
        apply hw.more
        rw [pow_succ]
        linarith only [mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ (7/5)^j by positivity)]
      have hh := he.pass (β:=β) h₀ (by linarith only [hs,hc.pos])
      have hv' : ∀ z, ‖glint l f U z‖ ≤ (K*upkeep)*(d/upkeep) := by
        rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
        exact fun z => (he.mean z).upper h₀.tone.quiet hv
      have hu' : ∀ z, d/upkeep ≤ ‖glint l f U z‖ := by
        intro z
        rw [div_le_iff₀ hp,mul_comm]
        exact ((he.mean z).lower h₀.tone.quiet hu).trans (he.rms h₀ z)
      rw [glint_append,pow_succ']
      simpa only [mul_assoc] using ih hh hw' (div_pos hd hp) hu' hv' (by positivity)

end Exciton.Glaze
