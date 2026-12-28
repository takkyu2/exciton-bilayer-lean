module

public import Exciton.HailRun

/-! One application of the geometric criterion to the original, unprojected shifts. -/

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


theorem run_nil (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (B : E →ₗ[ℝ] E) (S : Submodule ℝ E) :
    Run Ω Ω B B S [] (fun _ : Unit => 0) (fun _ => 0) 0 := by
  intro f d hf _
  exact ⟨f,by simpa only [add_zero] using hf,fun x _ => by simp [pool,addFields]⟩

theorem Passage.run [FiniteDimensional ℝ E] {S : Submodule ℝ E}
    (h : Passage Ω Ω' l L (fun i a => cap l (B (V i a))) P Q R α β)
    (hb : ∀ a ∈ l, B a = a) (hs : ∀ x ∈ S, L (cap l (B x)) = cap l (B x))
    (k : I → T → ℝ) :
    Run Ω Ω' B ((cap l).comp B) S l (Bath.total V) (Bath.total k) (32*(α*β)^2) := by
  intro f d hf hd
  refine ⟨_,h.hessian hf hd k,fun x hx => ?_⟩
  obtain ⟨g,H,j,_⟩ := hf.regular
  have h₁ := h.frame.stage j (by linarith only [hd,sq_nonneg (α*β)])
    L (B ∘ Bath.total V) (Bath.total k)
  have ht := h₁.2 (B x) (hs x hx)
  rw [addFields_pre]
  refine (pool_cap hb (addFields (B ∘ Bath.total V) (Bath.total k) (shell f)) x).trans ?_
  rw [Bath.total_linear B V,Bath.total_linear (cap l)] at ht
  rw [Bath.total_linear B V]
  exact ht


end Exciton.Glaze
