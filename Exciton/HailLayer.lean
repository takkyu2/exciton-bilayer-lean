module

public import Exciton.HailBounds

/-! A purely geometric criterion for a sweep and a layer, uniform in the on-site potential. -/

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

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {b b' : I → ℝ} {ρ : (I → T) → ℝ} {q : (I → T) → E}
    {U : (I → T) → E → ℝ} {G : (I → T) → E → E}

variable {V : I → T → E} {k : I → T → ℝ}

variable {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable {l m : List E} {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}


structure Passage (Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop) (l : List E)
    (L : E →ₗ[ℝ] E) (V : I → T → E) (P Q : I → E →ₗ[ℝ] E) (R : I → I → ℝ)
    (α β : ℝ) : Prop where
  frame : Frame l
  mirror : Mirror L
  nn : 0 ≤ α
  pos : 0 ≤ β
  dual : ∀ i x y, dot (Q i x) (P i y) = dot x y
  small : ∀ i a b, ‖P i (V i a - V i b)‖ ≤ α
  dist : Apart Q V α R
  rates : ∀ i j, 0 ≤ R j i
  tests : ∀ i, Routes Ω l (1/16) (P i) 0
  zero : Ω' LinearMap.id 0
  next : ∀ W B, Ω' W B → Cover Q L W R β ∧ Fits W B (1/16) ∧
    (∀ y, ‖W (L y)‖ ≤ ‖W y‖) ∧ Routes Ω l (1/16) W (L.comp (B.comp L))

theorem Routes.reduce (h : Routes Ω l D W B) (hd : 0 ≤ d) (he : d ≤ D) :
    Routes Ω l d W B := ⟨h.1,h.2.mono hd he⟩

theorem Passage.hessian [FiniteDimensional ℝ E] (h : Passage Ω Ω' l L V P Q R α β)
    (hf : Bounds Ω f d) (hd : d + 32*(α*β)^2 ≤ 1/16) (k : I → T → ℝ) :
    Bounds Ω' (layerF L V k (sweep l f)) (d + 32*(α*β)^2) := by
  have h₀ := hf.le
  have h₁ : d ≤ 1/16 := by linarith only [hd,sq_nonneg (α*β)]
  obtain ⟨g,H,j,hg⟩ := hf.move h₁ h.frame
  have hm (i : I) (x y : E) : ‖P i (H x y)‖ ≤ ‖P i y‖ := by
    have ht := hg _ _ ((h.tests i).reduce h₀ h₁) x
    exact (Expense.base ht h₀ y).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have hl : Layer P Q L V H R α β :=
    ⟨h.mirror,h.nn,h.pos,h.rates,h.dist,h.dual,h.small,hm⟩
  have ht := hl.jet j (h.next _ _ h.zero).1 k
  have h₂ : 0 ≤ d+32*(α*β)^2 := by positivity
  have hv (W B) (hw : Ω' W B) (x : E) :
      Graph W B (layerH L V k (sweep l f) g H x) 0 (d+32*(α*β)^2) 0 := by
    obtain ⟨h₃,h₄,h₅,h₆⟩ := h.next W B hw
    exact hl.graph j h₃ k h₀ (h₄.reduce h₂ hd) h₅ (hg _ _ (h₆.reduce h₀ h₁)) x
  exact ⟨_,_,ht.tight h₂ (hv _ _ h.zero),hv⟩


end Exciton.Glaze
