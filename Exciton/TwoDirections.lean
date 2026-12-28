module

public import Exciton.Curvature

/-! Interchange the time and flux derivatives of a smooth kernel. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → ℝ → F} {s t : ℝ}

def Joint (f : ℝ → ℝ → F) := ContDiff ℝ ∞ (Function.uncurry f)

def ds (f : ℝ → ℝ → F) (s t : ℝ) := deriv (fun x => f x t) s
def dt' (f : ℝ → ℝ → F) (s t : ℝ) := deriv (f s) t

namespace Joint

theorem smooth (h : Joint f) : ContDiff ℝ ∞ (Function.uncurry f) := h

theorem left (h : Joint f) (t : ℝ) : ContDiff ℝ ∞ (fun s => f s t) :=
  h.smooth.comp (contDiff_id.prodMk contDiff_const)

theorem right (h : Joint f) (s : ℝ) : ContDiff ℝ ∞ (f s) :=
  h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem ds_eq (h : Joint f) (s t : ℝ) :
    ds f s t = fderiv ℝ (Function.uncurry f) (s,t) (1,0) :=
  by
    unfold ds
    exact (((h.smooth.differentiable (by simp)) (s,t)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))).deriv

theorem dt_eq (h : Joint f) (s t : ℝ) :
    dt' f s t = fderiv ℝ (Function.uncurry f) (s,t) (0,1) :=
  by
    unfold dt'
    exact (((h.smooth.differentiable (by simp)) (s,t)).hasFDerivAt.comp_hasDerivAt (l := Function.uncurry f) t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).deriv

theorem df (h : Joint f) : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry f)) :=
  h.smooth.fderiv_right (by simp)

theorem fst (h : Joint f) : Joint (ds f) := by
  unfold Joint Function.uncurry
  simp only [h.ds_eq]
  exact h.df.clm_apply contDiff_const

theorem snd (h : Joint f) : Joint (dt' f) := by
  unfold Joint Function.uncurry
  simp only [h.dt_eq]
  exact h.df.clm_apply contDiff_const

set_option maxHeartbeats 600000 in
theorem swap (h : Joint f) (s t : ℝ) : ds (dt' f) s t = dt' (ds f) s t := by
  have h₁ := (h.df.differentiable (by simp) (s,t)).hasFDerivAt
  have h₂ := (h₁.comp_hasDerivAt (l := fderiv ℝ (Function.uncurry f)) s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))).clm_apply
    (hasDerivAt_const s ((0,1) : ℝ × ℝ))
  have h₃ := (h₁.comp_hasDerivAt (l := fderiv ℝ (Function.uncurry f)) t ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))).clm_apply
    (hasDerivAt_const t ((1,0) : ℝ × ℝ))
  simp only [ContinuousLinearMap.map_zero,add_zero,Function.comp_def] at h₂ h₃
  change deriv (fun x => dt' f x t) s = deriv (fun y => ds f s y) t
  simp only [h.dt_eq,h.ds_eq,h₂.deriv,h₃.deriv]
  exact h.smooth.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem turn (h : Joint f) (s t : ℝ) :
    HasDerivAt (fun y => deriv (fun x => f x y) s) (deriv (fun x => deriv (f x) t) s) t := by
  change HasDerivAt (ds f s) (ds (dt' f) s t) t
  rw [h.swap]
  exact ((h.fst.right s).differentiable (by simp) t).hasDerivAt

theorem twist (h : Joint f) (s t : ℝ) :
    HasDerivAt (fun y => deriv (deriv fun x => f x y) s)
      (deriv (deriv fun x => deriv (f x) t) s) t := by
  change HasDerivAt (ds (ds f) s) (ds (ds (dt' f)) s t) t
  rw [show ds (dt' f) = dt' (ds f) from funext fun i => funext fun j => h.swap i j,
    h.fst.swap]
  exact ((h.fst.fst.right s).differentiable (by simp) t).hasDerivAt

end Joint

end Winding

end Exciton
