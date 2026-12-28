module

public import Exciton.HailSingle

/-! Simultaneous field reversal after all sweeps, and the first derivative at zero. -/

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


theorem pool_flip (l : List E) (h : ∀ x, f (-x) = f x) (x : E) :
    pool l f (-x) = pool l f x := by
  induction l generalizing f with
  | nil => exact h x
  | cons a l ih =>
    rw [pool]
    apply ih
    intro y
    have he (t : ℝ) : f (-y+t • a) = f (y+(-t) • a) := by
      rw [← h (-y+t • a),neg_add,neg_neg,neg_smul]
    simp only [he]
    exact integral_neg_eq_self (fun t : ℝ => f (y+t • a)) volume

theorem addFields_flip (τ : Equiv.Perm I) (hq : ∀ i, q (τ i) = -q i)
    (hb : ∀ i, b (τ i) = b i) (h : ∀ x, f (-x) = f x)
    (B : E →ₗ[ℝ] E) (x : E) :
    addFields q b (shell f ∘ B) (-x) = addFields q b (shell f ∘ B) x := by
  rw [addFields,← Equiv.sum_comp τ,addFields]
  refine sum_congr rfl fun i _ => ?_
  rw [hb,hq,← neg_add,Function.comp_apply,map_neg,Function.comp_apply,shell,shell,norm_neg,h]

theorem Jet.still (j : Jet f g H D) (he : ∀ t : ℝ, f (-(t • x)) = f (t • x)) :
    dot x (g 0) = 0 := by
  have hd := j.value 0 x 0
  have ht := j.value 0 (-x) 0
  have hn : dot (-x) (g 0) = -dot x (g 0) := by
    rw [dot_swap,map_neg,dot_swap]
  simp only [zero_smul,zero_add,smul_neg,neg_zero,he,hn] at hd ht
  linarith only [hd.unique ht]

theorem Run.even (h : Run Ω Ω' B C S l q b u)
    (hf : Bounds Ω f d) (hd : d+u ≤ 1/16) (he : ∀ x, f (-x) = f x)
    (τ : Equiv.Perm I) (hq : ∀ i, q (τ i) = -q i) (hb : ∀ i, b (τ i) = b i) :
    ∃ f' g' H', Jet f' g' H' (d+u) ∧
      (∀ x ∈ S, pool l (addFields q b (shell f ∘ B)) x = shell f' (C x)) ∧
      (∀ x ∈ S, dot (C x) (g' 0) = 0) := by
  obtain ⟨f',h',he'⟩ := h f d hf hd
  obtain ⟨g',H',j',_⟩ := h'.regular
  refine ⟨f',g',H',j',he',fun x hx => j'.still fun t => ?_⟩
  have ht := S.smul_mem t hx
  have hm := pool_flip l (addFields_flip τ hq hb he B) (t • x)
  rw [he' _ (S.neg_mem ht),he' _ ht,map_neg,map_smul,shell,shell,norm_neg,
    Real.exp_eq_exp,sub_right_inj] at hm
  exact hm


end Exciton.Glaze
