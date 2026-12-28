module

public import Exciton.BorealScreen

/-! Orthonormal lists spanning a family of local generators. -/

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

variable {J : Type} {F₀ : J → E} {s₀ t₀ : Finset J}


structure Sheet (F₀ : J → E) (s₀ : Finset J) (l : List E) : Prop where
  frame : Frame l
  fix : ∀ i ∈ s₀, cov l (F₀ i) = F₀ i
  span : ∀ M : Submodule ℝ E, (∀ i ∈ s₀, F₀ i ∈ M) → ∀ a ∈ l, a ∈ M

theorem sheet_nil (F₀ : J → E) : Sheet F₀ ∅ [] :=
  ⟨⟨by simp,by simp⟩,by simp,by simp⟩

theorem cov_in {M : Submodule ℝ E} (h : ∀ a ∈ l, a ∈ M) (x : E) : cov l x ∈ M := by
  induction l with
  | nil => exact M.zero_mem
  | cons a l ih =>
    rw [cov,LinearMap.add_apply,ray_apply]
    exact M.add_mem (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))
      (M.smul_mem _ (h a List.mem_cons_self))

theorem Sheet.cov_in (h : Sheet F₀ s₀ l) {M : Submodule ℝ E} (hm : ∀ i ∈ s₀, F₀ i ∈ M)
    (x : E) : cov l x ∈ M := Glaze.cov_in (h.span M hm) x

theorem Sheet.orth (h : Sheet F₀ s₀ l) (x : E) (i : J) (hi : i ∈ s₀) :
    dot (F₀ i) (cap l x) = 0 := by
  rw [cap_apply,map_sub,dot_cov,h.fix i hi,sub_self]

theorem Sheet.zero (h : Sheet F₀ s₀ l) (hx : ∀ i ∈ s₀, dot (F₀ i) x = 0) : cov l x = 0 :=
  cov_zero (h.span (LinearMap.ker (dot x)) (fun i hi =>
    LinearMap.mem_ker.mpr ((dot_swap _ _).trans (hx i hi))))

theorem Frame.cross (h : Frame (l++m)) (ha : a ∈ m) : cap l a = a := by
  rw [cap_apply,cov_zero (fun b hb => dot_swap _ _ |>.trans
    ((List.pairwise_append.mp h.orth).2.2 b hb a ha)),sub_zero]

theorem Frame.cap_split (h : Frame (l++m)) (x : E) : cap m (cap l x) = cap (l++m) x := by
  have he : cov m (cov l x) = 0 := cov_zero fun b hb => by
    rw [dot_swap,dot_cov]
    have hf := h.cross hb
    rw [cap_apply,sub_eq_self] at hf
    rw [hf,dot_swap,map_zero]
  rw [cap_apply,cap_apply,cap_apply,map_sub,he,sub_zero,cov_append,LinearMap.add_apply]
  abel

end Exciton.Glaze
