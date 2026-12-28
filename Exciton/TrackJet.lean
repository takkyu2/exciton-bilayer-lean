module

public import Exciton.GroundTrack

/-! The two perturbations agree to second order and have opposite velocities. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology Winding
open scoped ComplexOrder ComplexConjugate ContDiff
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U : ℝ} {A B : E → ℝ} {M : Mat (Fixed X m)}

theorem track_flip (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    track g m U (-A) = fun s => track g m U A (-s) := by
  funext s
  simp only [track,Pi.neg_apply,Winding.path,neg_smul,smul_neg]

theorem track_jet (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    deriv (track g m U (-A)) 0 = -deriv (track g m U A) 0 ∧
    deriv (deriv (track g m U (-A))) 0 = deriv (deriv (track g m U A)) 0 := by
  let f := track g m U A
  rw [track_flip,deriv_comp_neg,neg_zero]
  refine ⟨rfl,?_⟩
  rw [show deriv (fun s => f (-s)) = -(fun s => deriv f (-s)) from funext (deriv_comp_neg f)]
  have d := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp (track_smooth g m U A)).2).1
  have h : DifferentiableAt ℝ (fun s => deriv f (-s)) 0 :=
    (d _).comp _ (differentiableAt_id.neg)
  rw [h.hasDerivAt.neg.deriv,deriv_comp_neg,neg_zero,neg_neg]

theorem velocity_self (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    (deriv (track g m U A) 0).IsHermitian := by
  have h := ((contDiff_infty_iff_deriv.mp (track_smooth g m U A)).1 0).hasDerivAt
  have he : (fun s => star (track g m U A s)) = track g m U A := funext
    fun s => (track_self g m U A s).eq
  exact h.star.unique (he.symm ▸ h)


end EdgeLimit

end Exciton
