module

public import Exciton.FlintMoving

/-! The covariance budgets of two consecutive conditional expectations add. -/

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

variable {k : E → ℝ} {b' : E → E}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {A₁ A₂ : (E → ℝ) → E → ℝ} {H' H'' : E → E →ₗ[ℝ] E} {α β γ ε δ : ℝ}
    {S T S' T' : Submodule ℝ E}

theorem Moving.add (a₁ : Moving Ω Ω' H H' d ε T A₁ α)
    (a₂ : Moving Ω' Ω'' H' H'' ε γ T' A₂ β) (ht : T' ≤ T) :
    Moving Ω Ω'' H H'' d γ T' (A₂ ∘ A₁) (α+β) := by
  refine ⟨fun x => (a₂.mean x).compose (τ:=A₁) a₁.mean a₁.bounded,
    fun r hr => a₂.bounded _ (a₁.bounded r hr),
    fun z hz K r hr => a₂.record z hz K _ (a₁.record z (ht hz) K r hr),
    fun W M h => a₁.back _ _ (a₂.back _ _ h),?_⟩
  intro W M hm z hz w hw K c hk hc h₁ h₂ r h u v hr hh x
  rw [add_mul]
  exact (a₂.mean x).mixed (a₁.bounded _ hr.quiet) (a₁.bounded _ hh.quiet)
    (a₁.bounded _ (hr.quiet.prod hh.quiet))
    (a₁.mixed W M (a₂.back W M hm) z (ht hz) w (ht hw) K c hk hc h₁ h₂ r h u v hr hh)
    (a₂.mixed W M hm z hz w hw K c hk hc h₁ h₂ _ _ u v (a₁.record z (ht hz) u r hr)
      (a₁.record w (ht hw) v h hh) x)

theorem moving_id (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (H : E → E →ₗ[ℝ] E) (d : ℝ) (T : Submodule ℝ E) :
    Moving Ω Ω H H d d T id 0 :=
  ⟨fun _ => ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ he => he _⟩,
    fun _ hr => hr,fun _ _ _ _ hr => hr,fun _ _ h => h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by simp [Ineq]⟩

theorem Recorded.read (hr : Recorded Ω H d z K r) (hw : Ω W 0) (hd : 0 ≤ d) :
    ∃ b, Traced r b ∧ ∀ x, ‖W (b x)‖ ≤ d*‖W z‖ := by
  obtain ⟨_,b,h,hb⟩ := hr
  refine ⟨b,h,fun x => ?_⟩
  simpa only [augment,map_zero,zero_add] using
    Expense.at_test (hb _ _ hw x) hd (norm_nonneg _)

end Exciton.Glaze
