module

public import Exciton.HailLayer

/-! Reordering finite sums of translations with successive Gaussian integrals. -/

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


def addFields (q : I → E) (b : I → ℝ) (f : E → ℝ) (x : E) :=
  ∑ i, Real.exp (-b i) * f (x + q i)

omit [InnerProductSpace ℝ E] in
theorem addFields_add (f : E → ℝ) :
    addFields (fun ij : I × J => q ij.1 + r ij.2) (fun ij => b ij.1 + e ij.2) f =
      addFields r e (addFields q b f) := by
  funext x
  simp only [addFields,Fintype.sum_prod_type,neg_add,Real.exp_add,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show x+(q i+r j) = x+r j+q i by abel,mul_comm (Real.exp (-b i)),mul_assoc]

theorem addFields_pre (B : E →ₗ[ℝ] E) (q : I → E) (b : I → ℝ) (f : E → ℝ) :
    addFields q b (f ∘ B) = addFields (B ∘ q) b f ∘ B := by
  funext x
  simp only [addFields,Function.comp_apply,map_add]

theorem Admits.fields (h : Admits l f) (q : I → E) (b : I → ℝ) :
    Admits l (addFields q b f) ∧ pool l (addFields q b f) = addFields q b (pool l f) := by
  have hh := adm_sum (l:=l) (S:=univ) (u:=fun i x => Real.exp (-b i) * f (x+q i))
    (fun i _ => (h.translate _).scale _)
  refine ⟨hh.1,funext fun x => (hh.2 x).trans ?_⟩
  simp only [addFields,pool_mul,pool_shift]

theorem pool_eq_on {f' : E → ℝ} (hl : ∀ a ∈ l, a ∈ S)
    (he : ∀ x ∈ S, f x = f' x) (hx : x ∈ S) : pool l f x = pool l f' x := by
  induction l generalizing f f' with
  | nil => exact he x hx
  | cons a l ih =>
    rw [pool,pool]
    refine ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) fun y hy => ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      he _ (S.add_mem hy (S.smul_mem t (hl a List.mem_cons_self))))

theorem Frame.prefix (h : Frame (l++m)) : Frame l :=
  ⟨fun a ha => h.unit a (List.mem_append.mpr (Or.inl ha)),
    (List.pairwise_append.mp h.orth).1⟩

theorem Bounds.admits [FiniteDimensional ℝ E] (h : Bounds Ω f d) (hd : d ≤ 1/16)
    (hl : Frame l) (hb : ∀ a ∈ l, B a = a) : Admits l (shell f ∘ B) := by
  obtain ⟨g,H,j,_⟩ := h.regular
  exact (hl.resolve j hd).1.cap hb


end Exciton.Glaze
