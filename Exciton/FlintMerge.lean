module

public import Exciton.FlintRun
public import Exciton.CragBatch

/-! Reindex the common Gaussian sweep without changing the marked integrals. -/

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

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {S T S' T' : Submodule ℝ E} {I J : Type} [Fintype I] [Fintype J]
    {q : I → E} {k : I → ℝ} {q' : J → E} {k' : J → ℝ}

variable {α : ℝ}

theorem PairedRun.reindex (h : PairedRun Ω Ω' B C S T l q k u α) (a : J ≃ I)
    (hq : ∀ j, q' j = q (a j)) (hk : ∀ j, k' j = k (a j)) :
    PairedRun Ω Ω' B C S T l q' k' u α := by
  intro f g H d hf hd
  obtain ⟨f',g',H',hh,he,ht⟩ := h _ _ _ _ hf hd
  have hw (F : E → ℝ) : addFields q' k' F = addFields q k F := by
    funext x
    unfold addFields
    exact Fintype.sum_equiv a _ _ fun j => by rw [hq,hk]
  simp only [hw]
  exact ⟨f',g',H',hh,he,ht⟩

variable [DecidableEq I] {P Q : Finset I} {T₀ : Type} [Fintype T₀]
    {v₁ : I → T₀ → E} {f₁ : I → T₀ → ℝ}

omit [Fintype I] in
theorem PairedRun.merge (h : PairedRun Ω Ω' B C S T l
    (fun x : (P → T₀) × (Q → T₀) =>
      Bath.total (restrictTo P v₁) x.1 + Bath.total (restrictTo Q v₁) x.2)
    (fun x => Bath.total (restrictTo P f₁) x.1 + Bath.total (restrictTo Q f₁) x.2) u α)
    (he : Disjoint P Q) :
    PairedRun Ω Ω' B C S T l (Bath.total (restrictTo (P∪Q) v₁))
      (Bath.total (restrictTo (P∪Q) f₁)) u α :=
  h.reindex (fork T₀ he) (fork_total _ he) (fork_total _ he)

omit [Fintype I] in
theorem paired_empty (v : I → T₀ → E) (e : I → T₀ → ℝ)
    (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (S T : Submodule ℝ E) :
    PairedRun Ω Ω LinearMap.id LinearMap.id S T [] (Bath.total (restrictTo ∅ v))
      (Bath.total (restrictTo ∅ e)) 0 0 := by
  intro f g H d hf _
  refine ⟨f,g,H,by simpa using hf,fun x _ => ?_,id,by simpa using moving_id Ω H d T,
    fun r _ x _ => ?_⟩ <;> simp [pool,addFields,Bath.total]

end Exciton.Glaze
