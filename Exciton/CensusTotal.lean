module

public import Exciton.CensusNormal

/-! An absolute estimate that remains valid at zeros of the unperturbed number transform. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Census

variable {I : Type} [Fintype I] [DecidableEq I] {b : I → ℂ}
    {W : Finset I → ℂ} {c : I → ℝ}

theorem polynomial_bound (hw : ∀ J, ‖W J‖ ≤ ∏ i ∈ J, c i) :
    ‖polynomial b W‖ ≤ ∏ i, (c i + ‖b i‖) := by
  rw [polynomial,prod_add,powerset_univ]
  refine (norm_sum_le ..).trans (sum_le_sum fun J _ => ?_)
  rw [norm_mul,norm_prod,sdiff_eq_inter_compl,univ_inter,mul_comm]
  exact mul_le_mul_of_nonneg_right (hw J) (by positivity)

theorem polynomial_per_site (hw : ∀ J, ‖W J‖ ≤ ∏ i ∈ J, c i)
    {d : I → ℝ} {r s : ℝ} (hb : ∀ i, ‖b i‖ = d i * r)
    (hc : ∀ i, c i ≤ d i * s) :
    ‖polynomial b W‖ ≤ (∏ i, d i) * (s+r)^Fintype.card I := by
  refine (polynomial_bound hw).trans ?_
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => add_nonneg ?_ (norm_nonneg _)) ?_
  · have he := hw {i}
    simpa using (norm_nonneg _).trans he
  intro i _
  rw [hb i,mul_add]
  exact add_le_add_left (hc i) _

end Census

end Exciton
