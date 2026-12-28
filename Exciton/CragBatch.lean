module

public import Exciton.CragPass

/-! Combining independently indexed sign choices by disjoint union of the index sets. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}


variable {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {S : Submodule ℝ E} {I J T : Type} [Fintype I] [Fintype J]
    {q : I → E} {b : I → ℝ} {r : J → E} {e : J → ℝ}

theorem Run.reindex (h : Run Ω Ω' B C S l q b u) (a : J ≃ I)
    (hq : ∀ j, r j = q (a j)) (hb : ∀ j, e j = b (a j)) : Run Ω Ω' B C S l r e u := by
  intro f d hf hd
  obtain ⟨f',hh,he⟩ := h _ _ hf hd
  refine ⟨f',hh,fun x hx => ?_⟩
  have ht (F : E → ℝ) : addFields r e F = addFields q b F := by
    funext y
    unfold addFields
    exact Fintype.sum_equiv a _ _ fun j => by rw [hq,hb]
  rw [ht,he _ hx]

section

variable [DecidableEq I] {P Q : Finset I}

def restrictTo {M : Type} (P : Finset I) (f : I → T → M) : P → T → M := fun i => f i.val

def fork (T : Type) (h : Disjoint P Q) :
    (↥(P ∪ Q) → T) ≃ (P → T) × (Q → T) :=
  ((Equiv.Finset.union P Q h).symm.arrowCongr (Equiv.refl T)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [Fintype I] in
theorem fork_total {M : Type} [AddCommGroup M] (v : I → T → M) (h : Disjoint P Q)
    (x : ↥(P ∪ Q) → T) :
    Bath.total (restrictTo (P ∪ Q) v) x =
      Bath.total (restrictTo P v) (fork T h x).1 + Bath.total (restrictTo Q v) (fork T h x).2 := by
  unfold Bath.total
  rw [← Equiv.sum_comp (Equiv.Finset.union P Q h),Fintype.sum_sum_type]
  rfl

variable [Fintype T] {v₁ : I → T → E} {f₁ : I → T → ℝ}

omit [Fintype I] in
theorem Run.merge (h : Run Ω Ω' B C S l
    (fun x : (P → T) × (Q → T) =>
      Bath.total (restrictTo P v₁) x.1 + Bath.total (restrictTo Q v₁) x.2)
    (fun x => Bath.total (restrictTo P f₁) x.1 + Bath.total (restrictTo Q f₁) x.2) u)
    (he : Disjoint P Q) :
    Run Ω Ω' B C S l (Bath.total (restrictTo (P∪Q) v₁)) (Bath.total (restrictTo (P∪Q) f₁)) u :=
  h.reindex (fork T he) (fork_total _ he) (fork_total _ he)

omit [Fintype I] in
theorem run_empty (v : I → T → E) (f : I → T → ℝ)
    (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (S : Submodule ℝ E) :
    Run Ω Ω LinearMap.id LinearMap.id S [] (Bath.total (restrictTo ∅ v))
      (Bath.total (restrictTo ∅ f)) 0 := by
  intro f d hf _
  refine ⟨f,by simpa using hf,fun x _ => ?_⟩
  simp [pool,addFields,Bath.total]

end

end Exciton.Glaze
