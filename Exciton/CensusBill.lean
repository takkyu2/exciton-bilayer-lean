module

public import Exciton.CensusResum

/-! Pointwise majorants charge each selected clock exactly once. -/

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

structure Major (w : E → ℂ) (a : I → E → ℂ) (F : Finset E → I → ℂ)
    (c : I → ℝ) (M : I → E → ℝ) (τ : E → ℝ) : Prop where
  letter : ∀ i p, ‖a i p‖ ≤ M i p
  defect : ∀ S i, ‖F S i‖ ≤ c i * ∏ p ∈ S, M i p
  edge : ∀ p, ‖w p‖ * (∏ i, M i p) ≤ τ p

namespace Major
variable (h : Major w a F c M τ)
include h

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
theorem site (i : I) : 0 ≤ c i := by
  simpa using (norm_nonneg _).trans (h.defect ∅ i)

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
theorem scale (i : I) (p : E) : 0 ≤ M i p := (norm_nonneg _).trans (h.letter i p)

omit [Fintype E] [DecidableEq E] [DecidableEq I] in
theorem rate (p : E) : 0 ≤ τ p :=
  (mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => h.scale i p)).trans (h.edge p)

omit [Fintype E] [DecidableEq E] in
theorem join (B : Finset I) (p : E) :
    ‖pulse w a B p‖ * (∏ i ∈ B, M i p) ≤ τ p := by
  rw [pulse,norm_mul,norm_prod,mul_assoc,mul_comm (∏ i ∈ Bᶜ, ‖a i p‖)]
  refine le_trans ?_ (h.edge p)
  rw [← prod_mul_prod_compl B (fun i => M i p)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h.letter i p))
      (prod_nonneg fun i _ => h.scale i p)) (norm_nonneg _)

omit [Fintype E] [DecidableEq E] in
theorem regular (p : E) : ‖pulse w a ∅ p‖ ≤ τ p := by simpa using h.join ∅ p

omit [Fintype E] [DecidableEq E] in
theorem point (B : Finset I) (S : Finset E) :
    ‖part w a F B S‖ ≤ (∏ i ∈ B, c i) * ∏ p ∈ S, τ p := by
  rw [part,norm_mul,norm_prod,norm_prod]
  refine (mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => h.defect S i)) (by positivity)).trans ?_
  rw [prod_mul_distrib,prod_comm (s:=B) (t:=S),mul_left_comm,← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (prod_le_prod₀
    (fun p _ => mul_nonneg (norm_nonneg _) (prod_nonneg fun i _ => h.scale i p))
    (fun p _ => h.join B p)) (prod_nonneg fun i _ => h.site i)

omit [Fintype E] in
theorem packed (N : I → Finset E) (B : Finset I) :
    ‖inside N w a F B‖ ≤ (∏ i ∈ B, c i) * ∏ p ∈ nearby N B, (1+τ p) := by
  rw [inside,prod_one_add,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun S _ => h.point B S)

end Major

end Census

end Exciton
