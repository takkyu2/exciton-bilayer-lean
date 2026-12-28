module

public import Exciton.OpalTranslation

/-! A background shift small in the dual weight has bounded relative cost. -/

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

theorem DualBound.more (hw : DualBound W w K) (he : K ≤ d) : DualBound W w d :=
  fun v => (hw v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem Beam.changed (h₀ : Beam W P U α τ) (e : Lit W f) (hw : DualBound W w (10*α))
    (ha : 0 < α) (ht : 0 ≤ τ) (hs : τ ≤ 1/1000000) (hk : 0 ≤ K)
    (hv : ∀ x, ‖U (x+w)‖ ≤ K*‖U x‖) :
    Comparison W P U (shiftedCost f w U) (changeOf f w) α τ (1/1000) K 0 := by
  have hh := e.change hw ha
  refine ⟨h₀.shift e hw ha ht hs,⟨?_,by norm_num,le_rfl,hh.pos⟩,hk,Or.inl rfl,fun x => ?_⟩
  · obtain ⟨b,hb,he⟩ := hh.traced
    refine ⟨b,hb,fun y x => (he y x).trans ?_⟩
    have hn := hh.pos x
    gcongr
    norm_num
  rw [residual,zero_mul,sub_zero,shiftedCost,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (hh.pos _),mul_comm K,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv _) (hh.pos _)

variable [FiniteDimensional ℝ E]

theorem Process.displace (t₀ : Process W P τ f l α γ n₀) (h₀ : Beam W P U α τ)
    (hw : DualBound W w (10*α)) (hk : 0 ≤ K) (hv : ∀ x, ‖U (x+w)‖ ≤ K*‖U x‖)
    (hd : 0 < d) (hu : ∀ x, d ≤ ‖U x‖) (x : E) :
    ‖glint l f U (x+w)‖ ≤ 2*K*‖glint l f U x‖ := by
  have he : Lit W f ∧ 0 < α ∧ 0 ≤ τ ∧ τ ≤ 1/1000000 ∨ l = [] := by
    cases t₀ with
    | stop => exact Or.inr rfl
    | step e _ hc _ _ => exact Or.inl ⟨e,hc.pos,hc.tiny,hc.low⟩
  rcases he with ⟨e,ha,ht,hs⟩|rfl
  · have hb := t₀.compare (h₀.changed e hw ha ht hs hk hv) hd hu x
    obtain ⟨h₁,h₂⟩ := t₀.change_both w U
    rw [residual,h₂,zero_mul,sub_zero,shiftedCost,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (change_pos ..).le,norm_zero,h₁] at hb
    apply le_of_mul_le_mul_left _ (change_pos (sweep l f) w x)
    linarith only [hb]
  rw [glint_nil]
  linarith only [hv x,mul_nonneg hk (norm_nonneg (U x))]

end Exciton.Glaze
