module

public import Exciton.FlintStage

/-! Keep all bounded observation averages and compare their products. -/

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

variable {α β : ℝ}

def PairedRun (Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (B C : E →ₗ[ℝ] E) (S T : Submodule ℝ E) (l : List E) (q : I → E) (k : I → ℝ) (u α : ℝ) :=
  ∀ f g H d, Base Ω f g H d → d+u ≤ 1/12000 →
    ∃ f' g' H', Base Ω' f' g' H' (d+u) ∧
      (∀ x ∈ S, pool l (addFields q k (shell f ∘ B)) x = shell f' (C x)) ∧
      ∃ A₁, Moving Ω Ω' H H' d (d+u) T A₁ α ∧
        ∀ r, Quiet r → ∀ x ∈ S,
        pool l (addFields q k (observed f r ∘ B)) x = observed f' (A₁ r) (C x)

theorem PairedRun.append [FiniteDimensional ℝ E]
    (h : PairedRun Ω Ω' B C S T l q k u α) (h' : PairedRun Ω' Ω'' C L S' T' m q' k' v β)
    (h₁ : 0 ≤ u) (h₂ : 0 ≤ v) (hl : Frame l) (hb : ∀ a ∈ l, B a = a)
    (hm : ∀ a ∈ m, a ∈ S') (hs : S' ≤ S) (ht : T' ≤ T) (hr : ∀ i, q' i ∈ S) :
    PairedRun Ω Ω'' B L S' T' (l++m) (fun ij : I × J => q ij.1 + q' ij.2)
      (fun ij => k ij.1 + k' ij.2) (u+v) (α+β) := by
  intro f g H d hf hd
  rw [← add_assoc] at hd
  obtain ⟨f',g',H',hf',he,A₁,hm₁,hw⟩ := h f g H d hf (by linarith only [hd,h₂])
  obtain ⟨f'',g'',H'',hf'',he',A₂,hm₂,hw'⟩ := h' f' g' H' _ hf' hd
  have hd₀ : d ≤ 1/16 := by linarith only [hd,h₁,h₂]
  rw [← add_assoc]
  refine ⟨f'',g'',H'',hf'',fun x hx => ?_,_,hm₁.add hm₂ ht,fun r hq x hx => ?_⟩
  · have ha := hf.estimate.admits hd₀ hl hb
    rw [addFields_add,pool_append,((ha.fields q k).1.fields q' k').2,← he' x hx]
    refine pool_eq_on hm (fun y hy => ?_) hx
    exact sum_congr rfl fun i _ => congrArg (Real.exp (-k' i) * ·)
      (he _ (S.add_mem (hs hy) (hr i)))
  have ha : Admits l (observed f r ∘ B) := (hl.observe hf.jet hd₀ hq).1.cap hb
  rw [addFields_add,pool_append,((ha.fields q k).1.fields q' k').2,Function.comp_apply,← hw' _ (hm₁.bounded _ hq) x hx]
  refine pool_eq_on hm (fun y hy => ?_) hx
  exact sum_congr rfl fun i _ => congrArg (Real.exp (-k' i) * ·)
    (hw _ hq _ (S.add_mem (hs hy) (hr i)))

end Exciton.Glaze
