module

public import Exciton.FluxSquare

/-! Flux-square dissipation with the full interaction coefficient. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {s t U β : ℝ}

def touch (K : ℝ → Mat I) (D : ℝ → Mat I) (t : ℝ) (B : Mat I) (s : ℝ) :=
  pick K B t s * D s

theorem touch_smooth (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D) (t : ℝ) (B : Mat I) :
    ContDiff ℝ ∞ (touch K D t B) := ((slide_joint hk B).left t).mul hd

theorem touch_vector (K D : ℝ → Mat I) (t s : ℝ) (B : Mat I) (i : Bool) :
    vector (touch K D t B) i s = slide (K (dir i s)) B t * vector D i s := by
  cases i <;> simp [touch,vector,dir,pick]

theorem test_velocity (K D : ℝ → Mat I) (P : J → Mat I) (U β s t : ℝ) :
    HasDerivAt (test K P U β D s) (-U * ∑ j, test K P U β (touch K D t (P j)) s t) t := by
  have h := HasDerivAt.fun_sum (u := univ) (fun i _ => HasDerivAt.fun_sum (u := univ)
    (fun k _ => part_velocity (K (dir i s)) (K (dir k s)) P U β (vector D i s) (vector D k s) t))
  apply h.congr_deriv
  simp only [test,touch_vector,← Finset.mul_sum]
  congr 1
  rw [sum_comm (f := fun i : Bool => fun j : J => ∑ k : Bool,
      part (K (dir i s)) (K (dir k s)) P U β
        (slide (K (dir i s)) (P j) t * vector D i s)
        (slide (K (dir k s)) (P j) t * vector D k s) t) |>.symm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem energy_velocity (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (P : J → Mat I) (U β t : ℝ) :
    HasDerivAt (energy K P U β D)
      (-U * ∑ j, energy K P U β (touch K D t (P j)) t) t := by
  have h := (test_joint hk hd P U β).twist 0 t
  have hs (j : J) := (test_joint hk (touch_smooth hk hd t (P j)) P U β).left t
  apply h.congr_deriv
  simp only [(test_velocity K D P U β _ t).deriv]
  change quad (fun s => -U * ∑ j, test K P U β (touch K D t (P j)) s t) = _
  rw [quad_scale (ContDiff.sum fun j _ => hs j),quad_sum hs]
  rfl

end Winding

end Exciton
