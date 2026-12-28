module

public import Exciton.LieWords

/-! Only generators meeting the support already reached by a word contribute. -/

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

theorem commutator_quiet (h : Commute S A) (k : Commute S B) :
    Commute S (bracket A B) := (h.mul_right k).sub_right (k.mul_right h)

omit [Fintype E] in
theorem Seen.grow (h : Seen R T A) (hg : Seen R (N e) (R e)) :
    Seen R (N e ∪ T) (bracket (R e) A) := by
  intro i hi
  rw [mem_union,not_or] at hi
  exact commutator_quiet (hg _ hi.1) (h _ hi.2)

omit [Fintype E] [DecidableEq E] in
theorem Seen.stacked (h : Seen R T A) (k : Seen R T B) (t : ℝ) :
    Seen R T (t • A+B) := fun i hi => ((h i hi).smul_right _).add_right (k i hi)

omit [Fintype E] [DecidableEq E] in
theorem Seen.skip (h : Seen R T A) (he : e ∉ T) : bracket (R e) A = 0 :=
  sub_eq_zero.mpr (h e he).eq

omit [DecidableEq E] in
theorem Seen.split (h : Seen R T A) (n : ℕ) :
    (∑ u : Fin (n+1) → E, ‖chain R u A‖) =
      ∑ e ∈ T, ∑ u : Fin n → E, ‖chain R u (bracket (R e) A)‖ := by
  rw [series_words]
  simp_rw [chain_cons]
  symm
  apply sum_subset (subset_univ T)
  intro e _ he
  simp [h.skip he]

theorem choices (k n : ℕ) : k.ascFactorial (n+1) = k * (k+1).ascFactorial n := by
  induction n with
  | zero => simp [Nat.ascFactorial_succ]
  | succ n ih =>
    rw [Nat.ascFactorial_succ,ih,Nat.ascFactorial_succ]
    ring


end Circuit

end Exciton
