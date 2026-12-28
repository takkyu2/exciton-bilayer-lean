module

public import Exciton.FocalSize

/-! The commutator cost of a local rotation is independent of the norm of the exterior Hamiltonian. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}


omit [DecidableEq E] [Fintype E] in
theorem ad_sum (R : E → Mat I) (T : Finset E) (B : Mat I) :
    bracket (∑ i ∈ T, R i) B = ∑ i ∈ T, bracket (R i) B := by
  rw [opposite,map_sum,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => (opposite ..).symm

def turnCap (a b : ℝ) (Δ : ℕ) :=
  9 * (2*(Δ*a)*(Δ*(Δ*(2*a*b))) + 2*(Δ*a)*(2*(Δ*a)*(Δ*(b+b))))

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h


omit [DecidableEq E] [Fintype E] in
theorem patch_norm (hc : T.card ≤ Δ) :
    ‖∑ i ∈ T, h.generator i‖ ≤ Δ*(2*b/γ) :=
  local_sum_le h.bounds.norm h.bounds.nonneg hc

omit [DecidableEq E] in
theorem patch_tail (hc : T.card ≤ Δ) :
    cubicBound (∑ i ∈ T, h.generator i) A (∑ j, V j) ≤ turnCap (2*b/γ) b Δ := by
  have hb := h.size
  have ha := h.bounds.nonneg
  let M := ∑ i ∈ T, h.generator i
  have hm : ‖M‖ ≤ Δ*(2*b/γ) := h.patch_norm hc
  have hx : ‖bracket M A‖ ≤ Δ*(b+b) := by
    unfold M
    rw [ad_sum]
    refine local_sum_le (fun i => ?_) (by positivity) hc
    have he : bracket (h.generator i) A = first A h.generator V i - V i := by
      rw [first,linearTerm,add_sub_cancel_left]
    rw [he]
    exact (norm_sub_le ..).trans (add_le_add (h.high_bound i) (h.bounded i))
  have hv : ‖bracket M (∑ j, V j)‖ ≤ Δ*(Δ*(2*(2*b/γ)*b)) := by
    unfold M
    rw [ad_sum]
    exact local_sum_le (h.row_bound V h.bounded (fun i j hj =>
      (h.apart (fun hi => hj (h.cover.swap i j hi))).2)) (by positivity) hc
  have h₁ := (norm_bracket ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) hv (norm_nonneg _) (by positivity))
  have h₂ := (norm_bracket ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) hx (norm_nonneg _) (by positivity))
  have h₃ := (norm_bracket ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) h₂ (norm_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) (by norm_num : (0:ℝ) ≤ 9)

end Parts

end Circuit

end Exciton
