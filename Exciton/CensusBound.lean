module

public import Exciton.CensusNormal
public import Exciton.CensusBill

/-! Local summability costs an exponential only in the clocks touching the error set. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Census

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {J K B C : Finset I} {S T A L : Finset E} {i : I} {p : E}

variable (N : I → Finset E) (w : E → ℂ) (a : I → E → ℂ)
    (F : Finset E → I → ℂ) (b : I → ℂ)
variable {N w a F b} {c : I → ℝ} {M : I → E → ℝ} {τ : E → ℝ} {x : ℝ}

namespace Major
variable (h : Major w a F c M τ) (ht : ∀ p, τ p ≤ 1/2)
include h ht

omit [Fintype E] [DecidableEq E] in
theorem not_zero (p : E) : 1 + pulse w a ∅ p ≠ 0 := by
  intro he
  have hh := (h.regular p).trans (ht p)
  rw [eq_neg_of_add_eq_zero_right he,norm_neg,norm_one] at hh
  norm_num at hh

omit [Fintype E] [DecidableEq E] in
theorem single (p : E) : (1+τ p)/‖1 + pulse w a ∅ p‖ ≤ Real.exp (4*τ p) := by
  have hd : 1 - τ p ≤ ‖1 + pulse w a ∅ p‖ := by
    have hh := norm_sub_le (1 + pulse w a ∅ p) (pulse w a ∅ p)
    rw [add_sub_cancel_right,norm_one] at hh
    linarith [h.regular p]
  rw [div_le_iff₀ (norm_pos_iff.mpr (h.not_zero ht p))]
  have hn := h.rate p
  refine le_trans ?_ (mul_le_mul (Real.add_one_le_exp (4*τ p)) hd
    (by linarith [ht p]) (Real.exp_pos _).le)
  nlinarith [ht p]

omit [Fintype E] in
theorem weighted (N : I → Finset E) (B : Finset I) :
    ‖weight N w a F B‖ ≤ (∏ i ∈ B, c i) * Real.exp (4 * ∑ p ∈ nearby N B, τ p) := by
  rw [weight,norm_div]
  refine (div_le_div_of_nonneg_right (h.packed N B) (norm_nonneg _)).trans ?_
  rw [freeClocks,norm_prod,mul_div_assoc,← prod_div_distrib,mul_sum,Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ (fun p _ => h.single ht p))
    (prod_nonneg fun i _ => h.site i)
  intro p _
  exact div_nonneg (by linarith [h.rate p]) (norm_nonneg _)

omit ht in
omit [Fintype E] in
theorem overcount (N : I → Finset E) (B : Finset I) :
    ∑ p ∈ nearby N B, τ p ≤ ∑ i ∈ B, ∑ p ∈ N i, τ p := by
  induction B using Finset.induction_on with
  | empty => simp [nearby]
  | @insert i B hi ih =>
    rw [sum_insert hi,show nearby N (insert i B) = N i ∪ nearby N B by simp [nearby]]
    have he := sum_union_inter (s₁:=N i) (s₂:=nearby N B) (f:=τ)
    have hh : 0 ≤ ∑ p ∈ N i ∩ nearby N B, τ p := sum_nonneg fun p _ => h.rate p
    linarith

omit [Fintype E] in
theorem small (hc : ∀ i, (∑ p ∈ N i, τ p) ≤ x) (B : Finset I) :
    ‖weight N w a F B‖ ≤ ∏ i ∈ B, (c i * Real.exp (4*x)) := by
  refine (h.weighted ht N B).trans ?_
  rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((h.overcount N B).trans (sum_le_sum fun i _ => hc i)) (by norm_num)))
    (prod_nonneg fun i _ => h.site i)

end Major

end Census

end Exciton
