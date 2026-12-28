module

public import Exciton.RowHeat

/-! Counting spacetime sites layer by layer and detecting a missing layer. -/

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

def atTime (S : Finset (Fin n × T)) (j : Fin n) :=
  univ.filter fun a => (j,a) ∈ S

theorem atTime_mem {S : Finset (Fin n × T)} {j : Fin n} {a : T} :
    a ∈ atTime S j ↔ (j,a) ∈ S := by simp [atTime]

theorem time_sum {B : Type} [AddCommMonoid B] (S : Finset (Fin n × T))
    (F : (Fin n × T) → B) :
    ∑ p ∈ S, F p = ∑ j, ∑ a ∈ atTime S j, F (j,a) := by
  have he : ∑ p : Fin n × T, (if p ∈ S then F p else 0) = ∑ p ∈ S, F p := by
    rw [← sum_filter]; simp
  rw [← he,Fintype.sum_prod_type]
  simp only [atTime,sum_filter]

theorem time_card (S : Finset (Fin n × T)) : ∑ j, (atTime S j).card = S.card := by
  simpa using (time_sum S (fun _ => (1:ℕ))).symm

theorem empty_layer {S : Finset (Fin n × T)} (h : S.card < n) :
    ∃ j, atTime S j = ∅ := by
  by_contra! h'
  have ht := sum_le_sum (s:=univ) fun (j : Fin n) _ =>
    (show 1 ≤ (atTime S j).card from card_pos.mpr (h' j))
  simp [time_card] at ht
  omega

theorem time_mask (S : Finset (Fin n × T)) (j : Fin n) :
    (fun a => mask S (j,a)) = mask (atTime S j) := by
  funext a
  simp [mask,atTime_mem]

end Cascade

end Exciton
