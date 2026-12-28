module

public import Exciton.DoubleCut

/-! Cauchy estimate in the extra current variable after the mixed finite differences. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}


variable {E : Type} [Fintype E] [DecidableEq E] {N : ℝ}
    {f : ℂ → Finset E → ℂ} {g : Finset E → ℂ}

theorem control_deriv (hf : ∀ S, Differentiable ℂ (fun z => f z S))
    (hd : ∀ S, HasDerivAt (fun z => f z S) (g S) 0)
    (hc : ∀ z : ℂ, ‖z‖ ≤ 1 → Control (mixed (f z)) univ N L) :
    Control (mixed g) univ N L := by
  intro I hI T hT hi
  let F := fun z => subtotal (mixed (f z)) I T
  have hp : Differentiable ℂ F := by
    unfold F subtotal Expansion.mixed
    exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      (hf j).const_mul _
  have hh : HasDerivAt F (subtotal (mixed g) I T) 0 := by
    unfold F subtotal Expansion.mixed
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hd j).const_mul _
  rw [← hh.deriv]
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1)
    hp.diffContOnCl (fun w hw => hc w (by simpa using (Metric.mem_sphere.mp hw).le)
      I hI T hT hi)).trans_eq (by rw [div_one])


end Cascade

end Exciton
