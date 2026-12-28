module

public import Exciton.LiePiece

/-! Anchor the full conjugation series to one contact at a time. -/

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

theorem bracket_sum (R : E → Mat I) (A : Mat I) :
    bracket (∑ e, R e) A = ∑ e, bracket (R e) A := by
  rw [opposite,map_sum,← sum_neg_distrib]
  exact sum_congr rfl fun e _ => (opposite ..).symm

theorem nest_sum (S : Mat I) (V : E → Mat I) (n : ℕ) :
    nest S n (∑ e, V e) = ∑ e, nest S n (V e) := by
  rw [nest,map_sum]; rfl

def Seen (R : E → Mat I) (T : Finset E) (A : Mat I) :=
  ∀ e, e ∉ T → Commute (R e) A

def first (A : Mat I) (R V : E → Mat I) (e : E) :=
  linearTerm (R e) A (V e)

theorem first_sum (A : Mat I) (R V : E → Mat I) :
    linearTerm (∑ e, R e) A (∑ e, V e) = ∑ e, first A R V e := by
  simp only [first,linearTerm,sum_add_distrib,bracket_sum]

theorem piece_sum (A : Mat I) (R V : E → Mat I) (t : ℝ) :
    HasSum (fun n => ∑ e, piece (∑ i, R i) (V e) (first A R V e) t n)
      (actBy (t • ∑ i, R i) (A + t • ∑ e, V e) - A) := by
  apply (lie_piece (∑ i, R i) A (∑ e, V e) t).congr_fun
  intro n
  simp only [piece,first_sum,smul_sum,← sum_add_distrib,nest_sum]


end Circuit

end Exciton
