module

public import Exciton.DeskHom

/-! Exact factorization of the product heat operator before the intercell expansion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

def sumLocal (A : (i : I) → Mat (X i)) := ∑ i, insertAt X i (A i)

theorem exp_some (A : (i : I) → Mat (X i)) (s : Finset I) :
    exp (∑ i ∈ s, insertAt X i (A i)) =
    tensor (fun i => if i ∈ s then exp (A i) else 1) := by
  induction s using Finset.induction_on with
  | empty => simp [tensor_one]
  | @insert a s ha ih =>
    have hc : Commute (insertAt X a (A a)) (∑ i ∈ s, insertAt X i (A i)) := by
      apply Commute.sum_right
      intro i hi
      exact disjoint_at X (show a ≠ i from fun he => ha (he.symm ▸ hi)) _ _
    rw [sum_insert ha,Matrix.exp_add_of_commute _ _ hc,ih,← exp_at,insertAt,tensor_mul]
    apply congrArg tensor
    funext j
    by_cases he : j=a
    · subst j; simp [localize,ha]
    simp [localize,he]

theorem exp_sumLocal (A : (i : I) → Mat (X i)) :
    exp (sumLocal A) = tensor fun i => exp (A i) := by simpa only [sumLocal,mem_univ,ite_true] using exp_some A univ

omit [DecidableEq I] [(i : I) → Fintype (X i)] in
theorem tensor_diag (f : (i : I) → X i → ℂ) :
    tensor (fun i => diagonal (f i)) = diagonal (fun x : Word X => ∏ i, f i (x i)) := by
  ext u v
  rw [tensor_at,diagonal_apply]
  by_cases he : u=v
  · subst u; simp
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

omit [(i : I) → Fintype (X i)] in
theorem sum_diag (f : (i : I) → X i → ℂ) :
    sumLocal (fun i => diagonal (f i)) = diagonal (fun x : Word X => ∑ i, f i (x i)) := by
  classical
  ext u v
  rw [sumLocal,Matrix.sum_apply,diagonal_apply]
  split
  next he => subst u; simp [insert_apply,Except]
  next he =>
    refine sum_eq_zero ?_
    intro i _
    rw [insert_apply]
    split
    next hu => exact diagonal_apply_ne _ fun hi => he (funext fun j => by
      by_cases hj : j=i
      · subst j; exact hi
      exact hu j hj)
    rfl

end Desk

end Exciton
