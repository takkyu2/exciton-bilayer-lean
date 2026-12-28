module

public import Exciton.MicaRun

/-! One admissible layer with arbitrary observations carried by the same density. -/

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

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

theorem Passage.joint_run [FiniteDimensional ℝ E] {S T' : Submodule ℝ E}
    (h : Passage Ω Ω' l L (fun i a => cap l (B (V i a))) P Q R α β)
    (hq : ∀ i, Routes Ω l (1/16) (Q i) 0)
    (hb : ∀ a ∈ l, B a = a) (hs : ∀ x ∈ S, L (cap l (B x)) = cap l (B x))
    (ht : ∀ z ∈ T', L z = z) (k : I → T → ℝ) :
    JointRun Ω Ω' B ((cap l).comp B) S T' l (Bath.total V) (Bath.total k) (64*(α*β)^2) := by
  intro f g H d hf hd
  obtain ⟨g',H',he,h₁⟩ := h.record hq hf hd k
  have h₂ := hf.jet
  have h₃ : d ≤ 1/16 := by linarith only [hd,sq_nonneg (α*β)]
  refine ⟨_,g',H',he,fun x hx => ?_,fun z hz K r hr => ?_⟩
  · have hv := (h.frame.stage h₂ h₃ L (B ∘ Bath.total V) (Bath.total k)).2 (B x) (hs x hx)
    rw [addFields_pre]
    refine (pool_cap hb (addFields (B ∘ Bath.total V) (Bath.total k) (shell f)) x).trans ?_
    rw [Bath.total_linear B V,Bath.total_linear (cap l)] at hv
    rw [Bath.total_linear B V]
    exact hv
  refine ⟨_,h₁ z (ht z hz) K r hr,fun x hx => ?_⟩
  obtain ⟨_,b,hh,_⟩ := hr
  have hv := h.frame.vote h₂ h₃ hh.val hb (Bath.total V) (Bath.total k) (hs x hx)
  rw [Bath.total_linear B V,Bath.total_linear (cap l)] at hv
  exact hv

end Exciton.Glaze
