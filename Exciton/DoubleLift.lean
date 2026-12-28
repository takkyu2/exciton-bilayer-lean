module

public import Exciton.UnionH
public import Exciton.Port

/-! The simultaneous one-body action and its Lie rule on an exciton ladder operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}

variable {H S T : Mat I} {D' : Mat (I × I)}

omit [Fintype I] [DecidableEq I] in
theorem channel_add_l (A B C : Mat I) : channel (A+B) C = channel A C + channel B C := by
  simp only [channel,add_kronecker]

omit [Fintype I] [DecidableEq I] in
theorem channel_add_r (A B C : Mat I) : channel A (B+C) = channel A B + channel A C := by
  ext; simp [channel,kroneckerMap_apply,Matrix.map_apply,mul_add]

omit [Fintype I] [DecidableEq I] in
theorem channel_sub_l (A B C : Mat I) : channel (A-B) C = channel A C - channel B C := by
  ext; simp [channel,kroneckerMap_apply,Matrix.map_apply,sub_mul]

omit [Fintype I] [DecidableEq I] in
theorem channel_sub_r (A B C : Mat I) : channel A (B-C) = channel A B - channel A C := by
  ext; simp [channel,kroneckerMap_apply,Matrix.map_apply,mul_sub]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem channel_zero_l (A : Mat I) : channel (0:Mat I) A = 0 := by
  ext; simp [channel,kroneckerMap_apply]

omit [Fintype I] [DecidableEq I] in
@[simp] theorem channel_zero_r (A : Mat I) : channel A (0:Mat I) = 0 := by
  ext; simp [channel,kroneckerMap_apply]

omit [Fintype I] in
theorem lift_add (A B : Mat I) : liftField (A+B) = liftField A + liftField B := by
  simp only [liftField,channel_add_l,channel_add_r]; abel

omit [Fintype I] in
theorem lift_sub (A B : Mat I) : liftField (A-B) = liftField A - liftField B := by
  simp only [liftField,channel_sub_l,channel_sub_r]; abel

omit [Fintype I] in
theorem lift_real (A : Mat I) (a : ℝ) : liftField (a • A) = a • liftField A := by
  simp only [← Complex.coe_smul,liftField,channel_left,channel_right,Complex.conj_ofReal,smul_add]

omit [Fintype I] in
theorem lift_sum {X : Type} (s : Finset X) (f : X → Mat I) :
    liftField (∑ x ∈ s, f x) = ∑ x ∈ s, liftField (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftField]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,lift_add,ih]

theorem commutator (Z A B : Mat I) :
    bracket (liftField Z) (channel A B) =
      channel (Z*A - A*Z) B + channel A (Z*B - B*Z) := by
  change liftField Z * channel A B - channel A B * liftField Z = _
  simp only [liftField,Matrix.add_mul,Matrix.mul_add,channel_mul,one_mul,mul_one,channel_sub_l,
    channel_sub_r]; abel

theorem commute_lift (ha : Commute A B) :
    Commute (liftField A) (channel B B) := by
  apply sub_eq_zero.mp
  change bracket (liftField A) (channel B B) = 0
  rw [commutator,ha.eq,sub_self,channel_zero_l,channel_zero_r,add_zero]


end Virtual

end Exciton
