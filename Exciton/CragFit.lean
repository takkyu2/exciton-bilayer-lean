module

public import Exciton.BorealSheet

/-! Pulling back a test covariance through an orthogonal block that commutes with its weight. -/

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


theorem Frame.left (h : Frame (l++m)) (x : E) : cov l (cov m x) = 0 := by
  apply cov_zero
  intro a ha
  rw [dot_swap]
  exact dot_cov_zero ((List.pairwise_append.mp h.orth).2.2 a ha) x

theorem Frame.right (h : Frame (l++m)) (x : E) : cov m (cap l x) = cov m x := by
  have hz : cov m (cov l x) = 0 := cov_zero fun b hb => by
    rw [dot_swap,dot_cov]
    have hf := h.cross hb
    rw [cap_apply,sub_eq_self] at hf
    rw [hf,dot_swap,map_zero]
  rw [cap_apply,map_sub,hz,sub_zero]

theorem Frame.merge_fit (h : Frame (l++m)) (hc : ∀ x, cov l (W x) = W (cov l x))
    (hd : d^2 ≤ 1) (ht : Fits W (cov m) d) : Fits W (cov (l++m)) d := by
  intro x
  have he : inner ℝ (W (cov l x)) (W (cov m x)) = 0 := by
    change dot _ _ = 0
    rw [← hc,← dot_cov,hc,h.left,map_zero,map_zero]
  have hh := ht (cap l x)
  rw [h.right,cap_apply,map_sub,← hc] at hh
  rw [cov_append,LinearMap.add_apply,add_comm,map_add,norm_add_sq_real,he]
  have hp := h.prefix.pythagoras (W x)
  rw [hc] at hh hp
  linarith only [hh,hp,
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖W (cov l x)‖)]

theorem Mirror.scale_cov (h : Mirror L) (hl : ∀ a ∈ l, L a = a) :
    L.comp ((cov l).comp L) = cov l := by
  ext x
  rw [LinearMap.comp_apply,LinearMap.comp_apply,map_cov hl]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cov,LinearMap.add_apply,LinearMap.add_apply,ray_apply,ray_apply,h.symm,
      hl _ List.mem_cons_self,ih fun b hb => hl _ (List.mem_cons_of_mem _ hb)]

end Exciton.Glaze
