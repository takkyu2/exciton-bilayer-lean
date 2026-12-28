module

public import Exciton.FocalTerm

/-! Only links overlapping the chosen contact contribute to each of the two commutators. -/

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
theorem local_sum_le {f : E → Mat I} (hf : ∀ i, ‖f i‖ ≤ a)
    (ha : 0 ≤ a) (hc : T.card ≤ Δ) : ‖∑ i ∈ T, f i‖ ≤ Δ*a := by
  refine (norm_sum_le ..).trans ((sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

omit [DecidableEq E] in
theorem row_bound (F : E → Mat I) (hf : ∀ i, ‖F i‖ ≤ b)
    (hh : ∀ i j, j ∉ N i → Commute (h.generator i) (F j)) (i : E) :
    ‖bracket (h.generator i) (∑ j, F j)‖ ≤ Δ*(2*(2*b/γ)*b) := by
  have ha := h.bounds.nonneg
  have hb := h.size
  rw [map_sum,← sum_subset (subset_univ (N i))]
  · refine local_sum_le (fun j => (norm_bracket ..).trans ?_) (by positivity) (h.degree i)
    gcongr
    · exact h.bounds.norm i
    exact hf j
  exact fun j _ hj => sub_eq_zero.mpr (hh i j hj).eq

theorem region_norm (T : Finset E) (i : E) :
    ‖region T A h.generator V i‖ ≤ Δ*(2*(2*b/γ)*b) := by
  let F := first A (retain T h.generator) V
  have hl (j) (hj : j ∈ T) : F j = first A h.generator V j := by simp [F,first,retain,hj]
  have hr (j) (hj : j ∉ T) : F j = V j := by
    simp [F,first,retain,hj,linearTerm,opposite (0:Mat I)]
  have hf (j) : ‖F j‖ ≤ b := by
    by_cases hj : j ∈ T
    · rw [hl j hj]; exact h.high_bound j
    rw [hr j hj]; exact h.bounded j
  have hk (u j) (hj : j ∉ N u) : u ∉ N j := fun hu => hj (h.cover.swap _ _ hu)
  have hv (u j) (hj : j ∉ N u) := (h.apart (hk u j hj)).2
  have hh (u j) (hj : j ∉ N u) : Commute (h.generator u) (F j) := by
    by_cases ht : j ∈ T
    · rw [hl j ht]; exact h.bounds.vanish j u (hk u j hj)
    rw [hr j ht]; exact hv u j hj
  change ‖∑ j, (1/2:ℝ) • (bracket (h.generator i) (V j) + bracket (h.generator i) (F j))‖ ≤ _
  rw [← smul_sum,sum_add_distrib,← map_sum,← map_sum,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have he := (norm_add_le ..).trans (add_le_add (h.row_bound V h.bounded hv i) (h.row_bound F hf hh i))
  linarith

end Parts

end Circuit

end Exciton
