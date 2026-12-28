module

public import Exciton.LieTail

/-! A volume-independent radius for truncation to second order, including the nonnormal case. -/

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

def exchange (R V F : E → Mat I) (i j : E) :=
  (1/2:ℝ) • (bracket (R i) (V j) + bracket (R i) (F j))

omit [DecidableEq E] in
theorem exchange_sum (A : Mat I) (R V : E → Mat I) :
    secondTerm (∑ i, R i) A (∑ e, V e) =
      ∑ j, ∑ i, exchange R V (first A R V) i j := by
  rw [second_avg,first_sum]
  simp only [exchange,map_sum,bracket_sum,smul_sum,sum_add_distrib,smul_add]

omit [DecidableEq E] in
theorem Interaction.active (h : Interaction A R V N Δ a b) (j : E) :
    (∑ i, exchange R V (first A R V) i j) =
      ∑ i ∈ N j, exchange R V (first A R V) i j := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [exchange,(h.hop j).skip hi,(h.vanish j).skip hi,add_zero,smul_zero]

theorem Interaction.cubic (h : Interaction A R V N Δ a b) (ht : 2*a*Δ*|t| ≤ 1/2) :
    ‖actBy (t • ∑ i, R i) (A + t • ∑ e, V e) -
        (A + t • ∑ e, first A R V e +
          t^2 • ∑ j, ∑ i ∈ N j, exchange R V (first A R V) i j)‖ ≤
      Fintype.card E * (8*b*a^2*Δ^2*|t|^3) := by
  have hx := h.truncation ht 2
  rw [layers_two,exchange_sum,sub_sub] at hx
  simp_rw [h.active] at hx
  rw [add_assoc A]
  exact hx.trans_eq (by ring)


end Circuit

end Exciton
