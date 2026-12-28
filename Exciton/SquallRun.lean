module

public import Exciton.SquallLine

/-! A centered bound on the unprojected winding sum of the full iterated integral. -/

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


variable {Y : Type} [Fintype Y] {o : Y} {v₀ : Y × (J → ℤ) → E}
    {k : Y → ℝ} {θ : Y → J → ℝ}

def packet (f : E → ℝ) (l : List E) (q : I → E) (b : I → ℝ)
    (B : E →ₗ[ℝ] E) (v₀ : Y × (J → ℤ) → E) (k : Y → ℝ) (y : E) :=
  ∑' z, Real.exp (k z.1) * pool l (addFields q b (shell f ∘ B)) (v₀ z + y)

theorem Run.dip (h : Run Ω Ω' B C S l q b u)
    (hf : Bounds Ω f d) (hd : d+u ≤ 1/16) (he : ∀ x, f (-x) = f x)
    (τ : Equiv.Perm I) (hq : ∀ i, q (τ i) = -q i) (hb : ∀ i, b (τ i) = b i)
    (hh : Gap o (C ∘ v₀) k θ) (hi : Fintype.card Y ≤ 3) (hj : Fintype.card J ≤ 3)
    (hv : ∀ z, v₀ z ∈ S) (hy : y ∈ S) :
    (∀ x ∈ S, Summable (fun z =>
      Real.exp (k z.1) * pool l (addFields q b (shell f ∘ B)) (v₀ z + x))) ∧
    Dip (fun t : ℝ => packet f l q b B v₀ k (t • y)) (‖C y‖^2/8) := by
  obtain ⟨f',g',H',j,h₁,h₂⟩ := h.even hf hd he τ hq hb
  have he' (z) : dot ((C ∘ v₀) z) (g' 0) = 0 := h₂ _ (hv z)
  have hx (x : E) (hx : x ∈ S) :
      (fun z => Real.exp (k z.1) * pool l (addFields q b (shell f ∘ B)) (v₀ z+x)) =
        fun z => Real.exp (k z.1) * shell f' ((C ∘ v₀) z + C x) := by
    funext z
    rw [h₁ _ (S.add_mem (hv z) hx),map_add,Function.comp_apply]
  constructor
  · intro x hx'
    rw [hx x hx']
    exact (hh.mass j hd he' _).summable
  have ht : (fun t : ℝ => packet f l q b B v₀ k (t • y)) =
      (fun t : ℝ => wound (C ∘ v₀) k f' (t • C y)) := by
    funext t
    rw [packet,hx _ (S.smul_mem t hy),map_smul]
    rfl
  rw [ht]
  exact hh.line j hd he' hi hj (h₂ _ hy)


end Exciton.Glaze
