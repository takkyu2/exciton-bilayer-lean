module

public import Exciton.FragmentBill
public import Exciton.FragmentPair

/-! A bound on a whole occupied set independent of the total volume. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fragments

open Census
variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] {G : I → Finset I} {A B C : Finset I}
    {f : Finset K → Finset I} {P Q : Finset K} {S T : Finset E}
    {N : I → Finset E} {a : I → E → ℂ} {w : E → ℂ}
    {g : Finset K → Finset E → ℂ} {D : Finset E → I → ℂ} {b : I → ℂ}
    {F : Finset I → Finset E → ℂ}

variable {c : I → ℝ} {M : I → E → ℝ} {τ : E → ℝ} {x : ℝ} {l : ℕ}

namespace Cover
variable (h : Cover G f) (hk : ∀ B, (allowed f B).card ≤ l * B.card)
    (hm : Major w a D c M τ) (hg : Pay l f g c M)
include h hk hm hg

omit [Fintype E] [DecidableEq E] in
theorem point (B : Finset I) (S : Finset E) :
    ‖item w a (groupSum f g D) B S‖ ≤ (∏ i ∈ B, 2*c i) * ∏ p ∈ S, τ p := by
  rw [item,norm_mul,norm_prod]
  refine (mul_le_mul_of_nonneg_left (total h hk hm hg B S) (by positivity)).trans ?_
  rw [prod_mul_distrib,prod_comm (s:=B) (t:=S),mul_left_comm,← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun p _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => hm.scale i p))
    (fun p _ => hm.join B p)) (prod_nonneg fun i _ => mul_nonneg (by norm_num) (hm.site i))

omit [Fintype E] in
theorem packed (N : I → Finset E) (B : Finset I) :
    ‖insideOf N w a (groupSum f g D) B‖ ≤
      (∏ i ∈ B, 2*c i) * ∏ p ∈ nearby N B, (1+τ p) := by
  rw [insideOf,prod_one_add,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun S _ => h.point hk hm hg B S)

variable (ht : ∀ p, τ p ≤ 1/2)
include ht

omit [Fintype E] in
theorem weighted (N : I → Finset E) (B : Finset I) :
    ‖activity N w a (groupSum f g D) B‖ ≤
      (∏ i ∈ B, 2*c i) * Real.exp (4 * ∑ p ∈ nearby N B, τ p) := by
  rw [activity,norm_div]
  refine (div_le_div_of_nonneg_right (h.packed hk hm hg N B) (norm_nonneg _)).trans ?_
  rw [freeClocks,norm_prod,mul_div_assoc,← prod_div_distrib,mul_sum,Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ (fun p _ => hm.single ht p))
    (prod_nonneg fun i _ => mul_nonneg (by norm_num) (hm.site i))
  intro p _
  exact div_nonneg (by linarith [hm.rate p]) (norm_nonneg _)

omit [Fintype E] in
theorem small (hc : ∀ i, (∑ p ∈ N i, τ p) ≤ x) (B : Finset I) :
    ‖activity N w a (groupSum f g D) B‖ ≤ ∏ i ∈ B, (2*c i * Real.exp (4*x)) := by
  refine (h.weighted hk hm hg ht N B).trans ?_
  rw [prod_mul_distrib (f:=fun i => 2 * c i),← Real.exp_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((hm.overcount N B).trans (sum_le_sum fun i _ => hc i)) (by norm_num)))
    (prod_nonneg fun i _ => mul_nonneg (by norm_num) (hm.site i))

end Cover

end Fragments

end Exciton
