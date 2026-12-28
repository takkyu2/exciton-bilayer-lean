module

public import Exciton.HailSingle

/-! Orthogonal projection, including the case of an invariant spatial weight. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}


variable [FiniteDimensional ℝ E] {S T : Submodule ℝ E}

def screen (S : Submodule ℝ E) := S.starProjection.toLinearMap

theorem screen_mem (S : Submodule ℝ E) (x : E) : screen S x ∈ S :=
  (S.orthogonalProjectionOnto x).property

theorem screen_fix (hx : x ∈ S) : screen S x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem screen_mirror (S : Submodule ℝ E) : Mirror (screen S) :=
  ⟨fun x y => (S.inner_starProjection_left_eq_right x y).symm,S.norm_starProjection_apply_le⟩

theorem screen_ortho (hy : y ∈ S) (x : E) : dot y (x-screen S x) = 0 :=
  (S.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal _) y hy

theorem resolve (hy : y ∈ S) (hx : ∀ z ∈ S, dot z (x-y) = 0) :
    screen S x = y := by
  have hh := S.sub_mem (screen_mem S x) hy
  have he := hx _ hh
  have hf := screen_ortho hh x
  have hz := sub_eq_zero.mpr (he.trans hf.symm)
  rw [← map_sub,sub_sub_sub_cancel_left,dot_self] at hz
  exact sub_eq_zero.mp (by simpa using hz)

theorem screen_commute (hw : ∀ x y, dot x (W y) = dot (W x) y)
    (he : ∀ x ∈ S, W x ∈ S) (x : E) :
    screen S (W x) = W (screen S x) := by
  apply resolve (he _ (screen_mem S x))
  intro z hz
  rw [← map_sub,hw,screen_ortho (he _ hz)]

theorem screen_contract (hw : ∀ x y, dot x (W y) = dot (W x) y)
    (he : ∀ x ∈ S, W x ∈ S) (x : E) :
    ‖W (screen S x)‖ ≤ ‖W x‖ := by
  rw [← screen_commute hw he]
  exact (screen_mirror S).bound _

end Exciton.Glaze
