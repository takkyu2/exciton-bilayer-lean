module

public import Exciton.DeskSingle

/-! An embedding of a single matrix algebra into the many-body space and its functional calculus. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

variable (X : I → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (i : I)

theorem one_at : insertAt X i 1 = 1 := by
  rw [insertAt,← tensor_one X]
  apply congrArg tensor
  funext j
  by_cases he : j=i
  · subst j; simp [localize]
  simp [localize,he]

omit [(i : I) → Fintype (X i)] in
theorem smul_at (z : ℂ) (M : Mat (X i)) : insertAt X i (z • M) = z • insertAt X i M := by
  classical
  ext p q
  simp only [insert_apply,Matrix.smul_apply]
  split <;> simp

def inclusion : Mat (X i) →ₐ[ℂ] Mat (Word X) where
  toFun := insertAt X i
  map_zero' := by
    classical
    ext; simp [insert_apply]
  map_one' := one_at X i
  map_add' M N := by
    classical
    ext
    simp only [Matrix.add_apply,insert_apply]
    split <;> simp
  map_mul' M N := by
    rw [insertAt,insertAt,insertAt,tensor_mul]
    apply congrArg tensor
    funext j
    by_cases he : j=i
    · subst j; simp [localize]
    simp [localize,he]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_at,one_at]

theorem exp_at (M : Mat (X i)) : insertAt X i (exp M) = exp (insertAt X i M) :=
  map_exp (inclusion X i) (inclusion X i).toLinearMap.continuous_of_finiteDimensional M

theorem disjoint_at {i j : I} (h : i ≠ j) (M : Mat (X i)) (L : Mat (X j)) :
    Commute (insertAt X i M) (insertAt X j L) := by
  change _ * _ = _ * _
  rw [insertAt,insertAt,tensor_mul,tensor_mul]
  apply congrArg tensor
  funext k
  by_cases he : k=i
  · subst k; simp [localize,h]
  simp [localize,he]

end Desk

end Exciton
