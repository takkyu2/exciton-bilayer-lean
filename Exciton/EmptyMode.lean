module

public import Exciton.Vacua

/-! Vacancies, exclusion and local matrix units for one or two modes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}


def hollow (x : I) := bit x false * bit x true
def filled (x : I) := bit x true * bit x false

theorem hollow_flip (x : I) : (hollow x)ᵀ = hollow x := by
  simp [hollow,bit_transpose]

theorem partition_bit (x : I) : hollow x + filled x = 1 := bit_unit x false

theorem hollow_eq (x : I) : hollow x = 1 - filled x := eq_sub_of_add_eq (partition_bit x)

theorem anticomm (h : x ≠ y) (p q : Bool) : bit x p * bit y q = -(bit y q * bit x p) :=
  eq_neg_of_add_eq_zero_left (bit_cross h p q)

theorem hollow_through (h : x ≠ y) (p : Bool) : hollow x * bit y p = bit y p * hollow x := by
  rw [hollow,Matrix.mul_assoc,anticomm h true,Matrix.mul_neg,← Matrix.mul_assoc,
    anticomm h false,Matrix.neg_mul,neg_neg,Matrix.mul_assoc]

theorem filled_through (h : x ≠ y) (p : Bool) : filled x * bit y p = bit y p * filled x := by
  rw [show filled x = 1 - hollow x from eq_sub_of_add_eq' (partition_bit x),
    Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,hollow_through h]

theorem hollow_hollow (x y : I) : hollow x * hollow y = hollow y * hollow x := by
  by_cases h : x = y
  · rw [h]
  conv_lhs => rhs; unfold hollow
  rw [← Matrix.mul_assoc,hollow_through h,Matrix.mul_assoc,hollow_through h,← Matrix.mul_assoc]
  rfl

@[simp] theorem hollow_up (x : I) : hollow x * bit x true = 0 := by
  rw [hollow,Matrix.mul_assoc,bit_square,Matrix.mul_zero]

@[simp] theorem down_filled (x : I) : bit x false * hollow x = 0 := by
  rw [hollow,← Matrix.mul_assoc,bit_square,Matrix.zero_mul]

@[simp] theorem hollow_down (x : I) : hollow x * bit x false = bit x false := by
  rw [hollow_eq,Matrix.sub_mul,one_mul,filled,Matrix.mul_assoc,bit_square,Matrix.mul_zero,sub_zero]

@[simp] theorem up_hollow (x : I) : bit x true * hollow x = bit x true := by
  rw [hollow_eq,Matrix.mul_sub,mul_one,filled,← Matrix.mul_assoc,bit_square,Matrix.zero_mul,sub_zero]

theorem filled_up (x : I) : filled x * bit x true = bit x true := by
  rw [filled,Matrix.mul_assoc]
  exact up_hollow _

theorem up_filled (x : I) : bit x true * filled x = 0 := by
  rw [filled,← Matrix.mul_assoc,bit_square,Matrix.zero_mul]

theorem filled_hollow (x : I) : filled x * hollow x = 0 := by
  rw [filled,Matrix.mul_assoc,down_filled,Matrix.mul_zero]

theorem hollow_filled (x : I) : hollow x * filled x = 0 := by
  rw [filled,← Matrix.mul_assoc,hollow_up,Matrix.zero_mul]

def singleUp (x y : I) := bit x true * hollow y
def singleDn (x y : I) := hollow y * bit x false
def doubleUp (x y : I) := bit x true * bit y true
def doubleDn (x y : I) := bit y false * bit x false

theorem single_flip (x y : I) : (singleDn x y)ᵀ = singleUp x y := by
  simp [singleDn,singleUp,hollow_flip,bit_transpose]

theorem double_flip (x y : I) : (doubleDn x y)ᵀ = doubleUp x y := by
  simp [doubleDn,doubleUp,bit_transpose]

theorem single_down (h : x ≠ y) : singleDn x y * bit y false = -(doubleDn x y) := by
  rw [singleDn,doubleDn,Matrix.mul_assoc,anticomm h,Matrix.mul_neg,← Matrix.mul_assoc,hollow_down]

theorem single_up (h : x ≠ y) : singleDn x y * bit y true = 0 := by
  rw [singleDn,Matrix.mul_assoc,anticomm h,Matrix.mul_neg,← Matrix.mul_assoc,hollow_up,
    Matrix.zero_mul,neg_zero]

theorem double_down (h : x ≠ y) : doubleDn x y * bit y false = 0 := by
  rw [doubleDn,Matrix.mul_assoc,anticomm h,Matrix.mul_neg,← Matrix.mul_assoc,
    bit_square,Matrix.zero_mul,neg_zero]

theorem double_up (h : x ≠ y) : doubleDn x y * bit y true = -(singleDn x y) := by
  rw [doubleDn,singleDn,Matrix.mul_assoc,anticomm h,Matrix.mul_neg,← Matrix.mul_assoc]
  rfl

theorem up_split (x y : I) : bit x true = singleUp x y + doubleUp x y * bit y false := by
  rw [singleUp,doubleUp,Matrix.mul_assoc,← Matrix.mul_add,← filled,partition_bit,mul_one]

theorem down_split (x y : I) : bit x false = singleDn x y + singleUp y x * doubleDn x y := by
  rw [singleDn,singleUp,doubleDn,Matrix.mul_assoc (bit y true)]
  by_cases he : x = y
  · subst y
    simp
  rw [← Matrix.mul_assoc (hollow x),hollow_through he,Matrix.mul_assoc,hollow_down,
    ← Matrix.mul_assoc,← filled,← Matrix.add_mul,partition_bit,one_mul]

end Exciton.Cold
