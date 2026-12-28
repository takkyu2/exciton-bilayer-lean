module

public import Exciton.TurnEigen

/-! Independent local infinitesimal turns give additive increments at finite angles. -/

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


open Thermal Ribbon

theorem act_combine (hc : Commute S A) (B : Mat I) :
    actBy (S+A) B = actBy S (actBy A B) := by
  rw [actBy,Matrix.exp_add_of_commute _ _ hc,neg_add,add_comm (-S),
    Matrix.exp_add_of_commute _ _ hc.symm.neg_left.neg_right,actBy,actBy]
  simp only [Matrix.mul_assoc]

theorem act_diff_comm (hs : Commute S A) (hu : Commute S B ∨ Commute A B) :
    Commute S (actBy A B - B) := by
  rcases hu with hu|hu
  · exact (act_comm hs hu).sub_right hu
  rw [act_trivial hu,sub_self]
  exact Commute.zero_right _

omit [Fintype E] in
theorem act_disjoint (hc : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Commute (R i) (R j))
    (hu : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Commute (R i) (actBy (R j) A - A)) :
    actBy (∑ i ∈ T, R i) A = A + ∑ i ∈ T, (actBy (R i) A - A) := by
  induction T using Finset.induction_on with
  | empty => simp [actBy]
  | @insert i T hi ih =>
    have hd := mem_insert_self i T
    have ht := fun j (hj : j ∈ T) => (mem_insert.mpr (Or.inr hj) : j ∈ insert i T)
    have hne (j : E) (hj : j ∈ T) : i ≠ j := fun he => hi (he.symm ▸ hj)
    have hc' := Commute.sum_right _ _ _ fun j hj => hc i hd j (ht j hj) (hne j hj)
    have hu' := Commute.sum_right _ _ _ fun j hj => hu i hd j (ht j hj) (hne j hj)
    rw [sum_insert hi,sum_insert hi,act_combine hc',
      ih (fun j hj k hk => hc j (ht j hj) k (ht k hk))
        (fun j hj k hk => hu j (ht j hj) k (ht k hk)),act_add,act_trivial hu']
    abel

omit [Fintype E] in
theorem act_edges {U : Finset E} (ht : T ⊆ U)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Commute (R i) (R j))
    (hu : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Commute (R i) (actBy (R j) A - A))
    (hv : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Commute (R i) (V j)) :
    actBy (∑ i ∈ T, R i) (A + ∑ i ∈ U \ T, V i) =
      (A + ∑ i ∈ U, V i) + ∑ i ∈ T, (actBy (R i) A - (A + V i)) := by
  have hz : Commute (∑ i ∈ T, R i) (∑ i ∈ U \ T, V i) := by
    refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
    obtain ⟨hj',hn⟩ := mem_sdiff.mp hj
    exact hv i (ht hi) j hj' (fun h => hn (h ▸ hi))
  rw [act_add,act_trivial hz,act_disjoint
    (fun i hi j hj => hc i (ht hi) j (ht hj))
    (fun i hi j hj => hu i (ht hi) j (ht hj)),← sum_sdiff ht]
  simp only [← sub_sub,sum_sub_distrib]
  abel

end Circuit

end Exciton
