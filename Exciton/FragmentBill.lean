module

public import Exciton.FragmentLocal

/-! The entropy of mark configurations is paid per occupied cell. -/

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

def rebate (l : ℕ) : ℝ := Real.log 2 / (l+1)

theorem rebate_pos (l : ℕ) : 0 < rebate l := by
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

omit [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] in
theorem rebates (J : Finset K) (h : J.card ≤ l * B.card) :
    (∑ P ∈ J.powerset, rebate l ^ P.card) ≤ (2:ℝ)^B.card := by
  have hr := rebate_pos l
  have he := prod_one_add (f:=fun _ : K => rebate l) J
  simp only [prod_const] at he
  rw [← he]
  refine (pow_le_pow_left₀ (by positivity)
    (show 1+rebate l ≤ Real.exp (rebate l) by linarith [Real.add_one_le_exp (rebate l)])
    J.card).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_log (show (0:ℝ) < 2 by norm_num),← Real.exp_nat_mul,
    Real.exp_le_exp,mul_comm (B.card:ℝ),rebate,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rw [mul_assoc,mul_comm (B.card:ℝ),← mul_assoc,mul_comm (Real.log 2) _,mul_assoc]
  have hj : (J.card:ℝ) ≤ (l+1 : ℝ) * B.card := by
    have hc : (J.card:ℝ) ≤ (l:ℝ) * B.card := by exact_mod_cast h
    nlinarith [(show 0 ≤ (B.card:ℝ) by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hj (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le]

def Pay (l : ℕ) (f : Finset K → Finset I) (g : Finset K → Finset E → ℂ)
    (c : I → ℝ) (M : I → E → ℝ) : Prop :=
  ∀ P S, ‖g P S‖ ≤ rebate l ^ P.card * ∏ i ∈ f P, (c i * ∏ p ∈ S, M i p)

omit [Fintype E] [DecidableEq E] in
theorem total (h : Cover G f) (hk : ∀ B, (allowed f B).card ≤ l * B.card)
    (hm : Major w a D c M τ) (hg : Pay l f g c M) (B : Finset I) (S : Finset E) :
    ‖groupSum f g D B S‖ ≤ ∏ i ∈ B, (2*c i * ∏ p ∈ S, M i p) := by
  let v (i : I) := c i * ∏ p ∈ S, M i p
  have hv (i : I) : 0 ≤ v i := mul_nonneg (hm.site i) (prod_nonneg fun p _ => hm.scale i p)
  have he : (∏ i ∈ B, 2*v i) = (2:ℝ)^B.card * ∏ i ∈ B, v i := by
    rw [prod_mul_distrib,prod_const]
  simp only [mul_assoc (2:ℝ)]
  change _ ≤ ∏ i ∈ B, 2*v i
  rw [he]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (rebates _ (hk B))
    (prod_nonneg fun i _ => hv i)))
  rw [sum_mul]
  refine sum_le_sum fun P hp => ?_
  have hh := h.fits.mp (mem_powerset.mp hp)
  have hpv : ∏ i ∈ B, v i = (∏ i ∈ f P, v i) * ∏ i ∈ B \ f P, v i := by
    rw [← prod_union disjoint_sdiff_self_right,union_sdiff_of_subset hh]
  rw [norm_mul,norm_prod,hpv,← mul_assoc]
  exact mul_le_mul (hg P S) (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => hm.defect S i)) (by positivity)
    (mul_nonneg (pow_nonneg (rebate_pos _).le _) (prod_nonneg fun i _ => hv i))

end Fragments

end Exciton
