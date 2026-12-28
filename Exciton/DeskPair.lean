module

public import Exciton.DeskHeat

/-! Linear insertion of an arbitrary two-register operator. -/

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

open Classical in
def joint (X : I → Type) (i j : I) : Mat (X i × X j) →ₗ[ℂ] Mat (Word X) where
  toFun M := Matrix.of fun p q =>
    if ExceptTwo i j p q then M (p i,p j) (q i,q j) else 0
  map_add' M L := by
    ext p q
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' z M := by
    ext p q
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

open Classical in
omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (X i)] [(i : I) → DecidableEq (X i)] in
theorem joint_apply (i j : I) (M : Mat (X i × X j)) (p q : Word X) :
    joint X i j M p q = if ExceptTwo i j p q then M (p i,p j) (q i,q j) else 0 := rfl

theorem joint_tensor (hne : i ≠ j) (M : Mat (X i)) (L : Mat (X j)) :
    joint X i j (M ⊗ₖ L) = insertAt X i M * insertAt X j L := by
  ext p q
  rw [double_apply hne,joint_apply,kroneckerMap_apply]

theorem joint_one (hne : i ≠ j) : joint X i j 1 = 1 := by
  simpa [one_at] using joint_tensor (X:=X) hne 1 1

omit [(i : I) → Fintype (X i)] in
theorem insert_smul (i : I) (a : ℝ) (M : Mat (X i)) :
    insertAt X i (a • M) = a • insertAt X i M := by
  rw [← Complex.coe_smul,smul_at,Complex.coe_smul]

theorem insert_add (i : I) (M L : Mat (X i)) :
    insertAt X i (M+L) = insertAt X i M + insertAt X i L :=
  map_add (inclusion X i) M L

theorem insert_sum {J : Type} (i : I) (s : Finset J) (f : J → Mat (X i)) :
    insertAt X i (∑ j ∈ s, f j) = ∑ j ∈ s, insertAt X i (f j) :=
  map_sum (inclusion X i) f s

end Desk

end Exciton
