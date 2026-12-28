module

public import Exciton.VortCosine

/-! From a smooth real function on a Euclidean space to the line derivatives used by the sweeps. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {D : ℝ}

def raiseDual (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap

def raised (f : E → ℝ) (x : E) := raiseDual E (fderiv ℝ f x)

def curvature (f : E → ℝ) (x : E) : E →ₗ[ℝ] E :=
  ((raiseDual E).comp (fderiv ℝ (fderiv ℝ f) x)).toLinearMap

theorem dot_raise (u : E →L[ℝ] ℝ) (x : E) : dot x (raiseDual E u) = u x := by
  rw [dot_swap]
  exact InnerProductSpace.toDual_symm_apply

theorem dot_curvature (f : E → ℝ) (x y w : E) :
    dot y (curvature f x w) = fderiv ℝ (fderiv ℝ f) x w y := dot_raise _ _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem straight (x y : E) (t : ℝ) [NormedSpace ℝ E] :
    HasDerivAt (fun s : ℝ => x+s • y) y t := by
  simpa using (((hasDerivAt_id' t).smul_const y).const_add x)

theorem smooth_value (hf : ContDiff ℝ 2 f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x+s • y)) (dot y (raised f (x+t • y))) t := by
  rw [raised,dot_raise]
  exact ((hf.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t (straight x y t)

omit [FiniteDimensional ℝ E] in
theorem smooth_fst (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)

theorem smooth_slope (hf : ContDiff ℝ 2 f) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => raised f (x+s • y)) (curvature f (x+t • y) y) t := by
  exact (raiseDual E).hasFDerivAt.comp_hasDerivAt _
    ((((smooth_fst hf).differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t
      (straight x y t))

theorem smooth_jet (hf : ContDiff ℝ 2 f) (hd : 0 ≤ D)
    (hb : ∀ x y, ‖curvature f x y‖ ≤ D*‖y‖) :
    Jet f (raised f) (curvature f) D := by
  refine ⟨smooth_value hf,smooth_slope hf,?_,?_,hd,hb⟩
  · intro x y w
    have hc := (smooth_fst hf).continuous_fderiv (by norm_num)
    exact (raiseDual E).continuous.comp
      ((hc.comp (show Continuous (fun s : ℝ => x+s • y) by fun_prop)).clm_apply continuous_const)
  intro x y w
  rw [dot_curvature,dot_curvature]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _

end Exciton.Boreas.Vortex
