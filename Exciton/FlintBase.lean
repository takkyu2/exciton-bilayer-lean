module

public import Exciton.FlintAdd

/-! The Gaussian part of a sign layer has covariance cost one in dual units. -/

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

variable [FiniteDimensional ℝ E]

theorem Base.two_rates (hf : Base Ω f g H d) (hd : d ≤ 1/12000) (hl : Frame l)
    (hm : Reciprocal Ω W M) (hs : Safe W 0 l (1/16))
    (hk : 0 < K) (hc : 0 < c) (h₁ : ‖W z‖ ≤ K) (h₂ : ‖M w‖ ≤ c)
    (hr : Recorded Ω H d z u r) (hh : Recorded Ω H d w v h) (x : E) :
    Ineq (survey l f x) r h (K*c) := by
  have hn := hf.jet.nn
  have e : Tray l f g H d := ⟨hl,hf.jet,by linarith only [hd],hf.quiet⟩
  obtain ⟨br,h₃,h₄⟩ := hr.read hm.left hn
  obtain ⟨bh,h₅,h₆⟩ := hh.read hm.right hn
  refine e.two_rates hs hk hc hm.dual (fun x y => ?_) h₃ (fun x => ?_) h₅ (fun x => ?_) x
  · exact (Expense.base (hf.pure _ _ hm.left x) hn y).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · exact (h₄ x).trans (mul_le_mul hd h₁ (norm_nonneg _) (by norm_num))
  exact (h₆ x).trans (mul_le_mul hd h₂ (norm_nonneg _) (by norm_num))

end Exciton.Glaze
