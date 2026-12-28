module

public import Exciton.PlaceHop

/-! Extension by the identity on the remaining fermion modes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

def pad (Y : Type) [DecidableEq Y] (A : Mat (Fock X)) : Mat (Both X Y) := lace A 1

variable {A B : Mat (Fock X)}

omit [Fintype X] [DecidableEq X] in
theorem pad_add (Y : Type) [DecidableEq Y] (A B : Mat (Fock X)) :
    pad Y (A+B) = pad Y A + pad Y B := by
  rw [pad,lace,add_kronecker]; rfl

omit [Fintype X] [DecidableEq X] in
theorem pad_sub (Y : Type) [DecidableEq Y] (A B : Mat (Fock X)) :
    pad Y (A-B) = pad Y A - pad Y B := by
  ext i j
  simp only [pad,lace,submatrix_apply,kroneckerMap_apply,Matrix.sub_apply,sub_mul]

omit [Fintype X] [Fintype Y] in
theorem pad_one : pad Y (1:Mat (Fock X)) = 1 := by
  rw [pad,lace,one_kronecker_one,Matrix.submatrix_one_equiv]

omit [Fintype X] [DecidableEq X] in
theorem pad_real (Y : Type) [DecidableEq Y] (s : ℝ) (A : Mat (Fock X)) :
    pad Y (s • A) = s • pad Y A := by rw [pad,lace,smul_kronecker]; rfl

omit [Fintype X] [DecidableEq X] in
theorem pad_smul (Y : Type) [DecidableEq Y] (s : ℂ) (A : Mat (Fock X)) :
    pad Y (s • A) = s • pad Y A := by rw [pad,lace,smul_kronecker]; rfl

omit [Fintype X] [DecidableEq X] in
theorem pad_sum {ι : Type} [Fintype ι] (Y : Type) [DecidableEq Y] (A : ι → Mat (Fock X)) :
    pad Y (∑ i, A i) = ∑ i, pad Y (A i) := by
  ext i j
  simp only [pad,lace,submatrix_apply,kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

omit [DecidableEq X] in
theorem pad_mul (A B : Mat (Fock X)) : pad Y (A*B) = pad Y A * pad Y B := by
  simp only [pad,lace,Matrix.submatrix_mul_equiv,← mul_kronecker_mul,Matrix.one_mul]

omit [Fintype X] [DecidableEq X] in
theorem pad_adj (Y : Type) [DecidableEq Y] (A : Mat (Fock X)) :
    (pad Y A)ᴴ = pad Y Aᴴ := by
  simp only [pad,lace,conjTranspose_submatrix,conjTranspose_kronecker,conjTranspose_one]


end Embed

end Exciton
