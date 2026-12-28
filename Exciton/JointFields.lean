module

public import Exciton.RepulseOp

/-! The exact fermionic signs when two components are ordered consecutively. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def fields (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    X ⊕ Y → Mat (Finset X × Finset Y) :=
  Sum.elim (fun x => bit x true ⊗ₖ 1) (fun y => parity X ⊗ₖ bit y true)

theorem bit_odd (x y : X) : bit x true * bit y true + bit y true * bit x true = 0 := by
  by_cases h : x = y
  · rw [h,bit_square,zero_add]
  exact bit_cross h true true

theorem bit_ant (x y : X) : bit x false * bit y true + bit y true * bit x false =
    if x = y then 1 else 0 := by
  split
  · next h => subst x; exact bit_unit y false
  next h => exact bit_cross h false true

theorem fields_car (X Y : Type) [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] :
    Creators (fields X Y) := by
  constructor
  · rintro (x|y) (a|b) <;>
      simp only [fields,Sum.elim_inl,Sum.elim_inr,← mul_kronecker_mul,Matrix.one_mul,
        Matrix.mul_one,parity_sq]
    · rw [← add_kronecker,bit_odd]; simp
    · rw [parity_bit,← add_kronecker,add_neg_cancel]; simp
    · rw [parity_bit,← add_kronecker,neg_add_cancel]; simp
    rw [← kronecker_add,bit_odd]; simp
  rintro (x|y) (a|b) <;>
    simp only [fields,Sum.elim_inl,Sum.elim_inr,conjTranspose_kronecker,conjTranspose_one,
      bit_adj,Bool.not_true,parity_adj,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      parity_sq,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,ite_false]
  · rw [← add_kronecker,bit_ant]; split <;> simp
  · rw [parity_bit,← add_kronecker,add_neg_cancel]; simp
  · rw [parity_bit,← add_kronecker,neg_add_cancel]; simp
  rw [← kronecker_add,bit_ant]; split <;> simp

theorem first_side (x y : X) : fields X Y (.inl x) * (fields X Y (.inl y))ᴴ =
    singleHop x y ⊗ₖ 1 := by
  simp only [fields,Sum.elim_inl,conjTranspose_kronecker,conjTranspose_one,
    bit_adj,Bool.not_true,← mul_kronecker_mul,Matrix.one_mul,singleHop]

theorem last_side (x y : Y) : fields X Y (.inr x) * (fields X Y (.inr y))ᴴ =
    1 ⊗ₖ singleHop x y := by
  simp only [fields,Sum.elim_inr,conjTranspose_kronecker,parity_adj,bit_adj,
    Bool.not_true,← mul_kronecker_mul,parity_sq,singleHop]

theorem fields_number (i : X ⊕ Y) : fields X Y i * (fields X Y i)ᴴ = allProbes X Y i := by
  cases i
  · exact first_side ..
  exact last_side ..


end Virtual

end Exciton
