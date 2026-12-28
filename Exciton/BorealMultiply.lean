module

public import Exciton.BorealSheet

/-! A multiplier acting by scalars on each generator commutes with its covariance projection. -/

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


def ScalarOn (F₀ : J → E) (s₀ : Finset J) (W : E →ₗ[ℝ] E) :=
  ∀ i ∈ s₀, ∃ t : ℝ, W (F₀ i) = t • F₀ i

theorem Sheet.store (h : Sheet F₀ s₀ l) (he : ScalarOn F₀ s₀ W) (x : E) :
    cov l (W (cov l x)) = W (cov l x) := by
  have hh : cov l x ∈ LinearMap.ker ((cap l).comp W) := by
    refine h.cov_in (M:=LinearMap.ker ((cap l).comp W)) (fun i hi => ?_) x
    obtain ⟨r,hr⟩ := he i hi
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hr,map_smul,cap_apply,h.fix i hi,sub_self,
      smul_zero]
  rw [LinearMap.mem_ker,LinearMap.comp_apply,cap_apply,sub_eq_zero] at hh
  exact hh.symm

theorem Sheet.comm (h : Sheet F₀ s₀ l) (hw : ∀ x y, dot x (W y) = dot (W x) y)
    (he : ScalarOn F₀ s₀ W) (x : E) : cov l (W x) = W (cov l x) := by
  have hh : cov l (W (cap l x)) = 0 := by
    refine h.zero fun i hi => ?_
    obtain ⟨r,hr⟩ := he i hi
    rw [hw,hr,dot_swap,map_smul,dot_swap (cap l x),h.orth x i hi,smul_zero]
  rwa [cap_apply,map_sub,map_sub,h.store he,sub_eq_zero] at hh

theorem Sheet.contract (h : Sheet F₀ s₀ l) (hw : ∀ x y, dot x (W y) = dot (W x) y)
    (he : ScalarOn F₀ s₀ W) (x : E) : ‖W (cov l x)‖ ≤ ‖W x‖ := by
  rw [← h.comm hw he]
  exact h.frame.contract _

end Exciton.Glaze
