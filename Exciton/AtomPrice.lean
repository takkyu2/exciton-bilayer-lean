module

public import Exciton.AtomBond
public import Exciton.DoubleLift

/-! No virtual return energy is paid by two empty islands. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
theorem lower_empty (x : X) : bit x false * dock (X:=X) 0 = 0 := by
  ext i j
  have hj : j.val = ∅ := card_eq_zero.mp j.property
  simp [Matrix.mul_apply,dock,hj,bit]
  by_cases hx : x ∈ i <;> simp [flipAt,hx,(insert_nonempty x i).ne_empty.symm]

theorem empty_bridge (C : Matrix X Y ℂ) :
    Virtual.bridge C * dockPair (X:=X) (Y:=Y) 0 0 = 0 ∧ (Virtual.bridge C)ᴴ * dockPair (X:=X) (Y:=Y) 0 0 = 0 := by
  constructor
  · simp only [Virtual.bridge,dockPair,Matrix.sum_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
      ← mul_kronecker_mul,lower_empty,kronecker_zero,smul_zero,sum_const_zero]
  simp only [Virtual.bridge,dockPair,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_kronecker,bit_adj,Matrix.sum_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
    ← mul_kronecker_mul,Bool.not_true,lower_empty,zero_kronecker,Matrix.mul_zero,smul_zero,sum_const_zero]

theorem zero_channel {I J : Type} [Fintype I] [DecidableEq I]
    {A : Mat I} {B : Matrix I J ℂ} (he : A*B=0) :
    liftField A * Virtual.channel B B = 0 := by
  rw [liftField,Matrix.add_mul,channel_mul,channel_mul,he]
  ext
  simp [Virtual.channel]

theorem price_zero (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ)
    (M : Mat (Fixed X 0)) (P : Mat (Fixed Y 0)) : Virtual.price g f U C M P = 0 := by
  have ha := zero_channel (empty_bridge C).1
  have hb := zero_channel (empty_bridge C).2
  simp only [Virtual.price,returns,stays,Virtual.population,Matrix.mulVec_mulVec,
    Matrix.neg_mul,Matrix.add_mul,Matrix.mul_assoc,lift_adj,
    ha,hb,Matrix.mul_zero,add_zero,neg_zero,Matrix.zero_mulVec,dotProduct_zero]

end Atom

end Exciton
