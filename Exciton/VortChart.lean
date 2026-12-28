module

public import Exciton.VortLabels

/-! Coordinates on an ordered orthonormal frame and continuity of a potential with bounded Hessian. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Glaze MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l w : List E}
    {v : E} {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {D : ℝ}


def chart (l : List E) : (Fin l.length → ℝ) →ₗ[ℝ] E where
  toFun t := ∑ i, t i • l.get i
  map_add' t u := by simp [add_smul,sum_add_distrib]
  map_smul' c t := by simp [smul_sum,smul_smul]

theorem chart_apply (l : List E) (t : Fin l.length → ℝ) :
    chart l t = ∑ i, t i • l.get i := rfl

theorem chart_cons (a : E) (l : List E) (z : ℝ × (Fin l.length → ℝ)) :
    chart (a::l) ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ)
      (0 : Fin (l.length+1))).symm z) = z.1 • a + chart l z.2 := by
  rw [chart_apply]
  erw [Fin.sum_univ_succ (n:=l.length)]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
  rfl

theorem chart_cont (l : List E) : Continuous (chart l) := (chart l).continuous_of_finiteDimensional

theorem jet_lips (h : Jet f g H D) (x y : E) :
    |f y-f x| ≤ ‖y-x‖*(‖g x‖+2*D*‖y-x‖) := by
  have hl := h.energy x (y-x) 1
  have hu := h.energy y (x-y) 1
  have hg := h.grad_bound x (y-x) 1
  simp only [one_smul,add_sub_cancel,abs_one,mul_one,norm_sub_rev x y] at hl hu hg
  rw [abs_le]
  have hn := mul_nonneg h.nn (norm_nonneg (y-x))
  constructor <;> nlinarith only [hl,hu,mul_nonneg (norm_nonneg (y-x)) hn,
    mul_le_mul_of_nonneg_left hg (norm_nonneg (y-x))]

theorem jet_cont (h : Jet f g H D) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have he : Tendsto (fun y => ‖y-x‖*(‖g x‖+2*D*‖y-x‖)) (𝓝 x) (𝓝 0) := by
    simpa [ContinuousAt] using (show Continuous (fun y => ‖y-x‖*(‖g x‖+2*D*‖y-x‖)) by fun_prop).continuousAt (x:=x)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact jet_lips h x y) he

end Exciton.Boreas.Vortex
