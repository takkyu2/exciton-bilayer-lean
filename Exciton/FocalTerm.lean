module

public import Exciton.PartsEnergy
public import Exciton.TurnBound

/-! Rotate an arbitrary finite set of links while keeping all the other weak hoppings. -/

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


def retain (T : Finset E) (R : E → Mat I) (i : E) := if i ∈ T then R i else 0

omit [Fintype I] [DecidableEq I] in
theorem retain_sum (T : Finset E) (R : E → Mat I) :
    ∑ i, retain T R i = ∑ i ∈ T, R i := by simp [retain]

theorem focus_first (T : Finset E) (R V : E → Mat I) (A : Mat I) :
    linearTerm (∑ i ∈ T, R i) A (∑ i, V i) =
      (∑ i ∉ T, V i) + ∑ i ∈ T, first A R V i := by
  rw [← retain_sum,first_sum,← sum_sdiff (subset_univ T)]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hn := (mem_sdiff.mp hi).2
    simp [first,linearTerm,retain,hn,opposite (0 : Mat I)]
  exact sum_congr rfl fun i hi => by simp [first,retain,hi]

def region (T : Finset E) (A : Mat I) (R V : E → Mat I) (i : E) :=
  ∑ j, exchange R V (first A (retain T R) V) i j

theorem focus_second (T : Finset E) (R V : E → Mat I) (A : Mat I) :
    secondTerm (∑ i ∈ T, R i) A (∑ i, V i) =
      ∑ i ∈ T, region T A R V i := by
  rw [← retain_sum,exchange_sum,sum_comm,← sum_subset (subset_univ T)]
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => by
      simp only [exchange,retain,hi,ite_true]
  intro i _ hi
  exact sum_eq_zero fun j _ => by
    simp [exchange,show retain T R i = 0 by simp [retain,hi],opposite (0 : Mat I)]

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

theorem region_low {i : E} (hi : i ∈ T) :
    P₀ i * region T A h.generator V i * P₀ i = h.effective i := by
  rw [region,Matrix.mul_sum,Matrix.sum_mul,sum_eq_single i]
  · have he : first A (retain T h.generator) V i = (1-P₀ i)*V i*(1-P₀ i) := by
      rw [← h.leading]; simp [first,retain,hi]
    rw [exchange,he]
    exact (h.well i).paired _
  · intro j _ hj
    obtain ⟨S,hi',hj',hl,hr,hv,hjv⟩ := h.parity i j
    have hs : Flips S (h.generator i) := (h.well i).pivot_flips hi' hv
    have hp : Commute S (1-P₀ j) :=
      (Commute.one_right _).sub_right ((h.well j).projection_commutes hj'.symm).symm
    have hd : Commute S (first A (retain T h.generator) V j) := by
      by_cases ht : j ∈ T
      · rw [show first A (retain T h.generator) V j = first A h.generator V j by
          simp [first,retain,ht],h.leading]
        exact (hp.mul_right (hjv hj.symm)).mul_right hp
      simpa [first,linearTerm,retain,ht,opposite (0 : Mat I)] using hjv hj.symm
    rw [exchange,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,
      (hs.ad (hjv hj.symm)).sandwich hl hr,(hs.ad hd).sandwich hl hr,add_zero,smul_zero]
  simp

end Parts

end Circuit

end Exciton
