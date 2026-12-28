module

public import Exciton.HailOrder

/-! Composition of consecutive layers with additive cost and a restricted background subspace. -/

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

variable {l m : List E} {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

variable {S T : Submodule ℝ E} {I J : Type} [Fintype I] [Fintype J]
    {q : I → E} {b : I → ℝ} {r : J → E} {e : J → ℝ}
    {Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}


def Run (Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (B C : E →ₗ[ℝ] E) (S : Submodule ℝ E) (l : List E) (q : I → E) (b : I → ℝ) (u : ℝ) :=
  ∀ (f : E → ℝ) (d : ℝ), Bounds Ω f d → d+u ≤ 1/16 →
    ∃ f', Bounds Ω' f' (d+u) ∧ ∀ x ∈ S, pool l (addFields q b (shell f ∘ B)) x = shell f' (C x)

variable [FiniteDimensional ℝ E]

theorem Run.append (h : Run Ω Ω' B C S l q b u) (h' : Run Ω' Ω'' C L T m r e v)
    (h₁ : 0 ≤ u) (h₂ : 0 ≤ v) (hl : Frame l) (hb : ∀ a ∈ l, B a = a)
    (hm : ∀ a ∈ m, a ∈ T) (hs : T ≤ S) (hr : ∀ i, r i ∈ S) :
    Run Ω Ω'' B L T (l++m) (fun ij : I × J => q ij.1 + r ij.2)
      (fun ij => b ij.1 + e ij.2) (u+v) := by
  intro f d hf hd
  rw [← add_assoc] at hd
  obtain ⟨f',hf',he⟩ := h f d hf (by linarith only [hd,h₂])
  obtain ⟨f'',hf'',he'⟩ := h' f' _ hf' hd
  have ha := hf.admits (by linarith only [hd,h₁,h₂]) hl hb
  refine ⟨f'',by rw [← add_assoc]; exact hf'',fun x hx => ?_⟩
  rw [addFields_add,pool_append,((ha.fields q b).1.fields r e).2,← he' x hx]
  refine pool_eq_on hm (fun y hy => ?_) hx
  exact sum_congr rfl fun i _ => congrArg (Real.exp (-e i) * ·)
    (he _ (S.add_mem (hs hy) (hr i)))

theorem Run.finish (h : Run Ω Ω' B C S l q b u)
    (hm : Frame m) (hc : ∀ a ∈ m, C a = a) (ht : ∀ a ∈ m, a ∈ S)
    (ho : Ω'' LinearMap.id 0) (hr : ∀ W M, Ω'' W M → Routes Ω' m (1/16) W M) :
    Run Ω Ω'' B ((cap m).comp C) S (l++m) q b u := by
  intro f d hf hd
  obtain ⟨f',hf',he⟩ := h f d hf hd
  have hh := hf'.sweep hd hm ho (fun _ _ hw => (hr _ _ hw).reduce hf'.le hd)
  obtain ⟨_,_,j,_⟩ := hf'.regular
  refine ⟨_,hh,fun x hx => ?_⟩
  rw [pool_append,pool_eq_on (f':=shell f' ∘ C) ht he hx]
  exact (pool_cap hc _ _).trans ((hm.resolve j hd).2.1 _)


end Exciton.Glaze
