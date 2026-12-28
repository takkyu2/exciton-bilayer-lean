module

public import Exciton.PoleSandwich

/-! The action of the squared layer difference on a transfer is a one-species double commutator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


def secondAd (A B : Mat I) := bracket A (bracket A B)

theorem diff_bracket (A B : Mat I) :
    bracket (diff A) (liftField B) = diff (bracket A B) := by
  change diff A * liftField B - liftField B * diff A = diff (A*B - B*A)
  simp only [diff,liftField,Matrix.mul_add,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,
    channel_mul,Matrix.one_mul,Matrix.mul_one,channel_sub_l,channel_sub_r]
  abel

theorem diff_twice (A B : Mat I) :
    bracket (diff A) (diff B) = liftField (bracket A B) := by
  change diff A * diff B - diff B * diff A = liftField (A*B - B*A)
  simp only [diff,liftField,Matrix.sub_mul,Matrix.mul_sub,channel_mul,Matrix.one_mul,
    Matrix.mul_one,channel_sub_l,channel_sub_r]
  abel

variable {P' : Mat (I × I)}

theorem square_transfer (h : diff A * P' = 0) (B : Mat I) :
    diff A * diff A * liftField B * P' = liftField (secondAd A B) * P' := by
  have he (Z : Mat (I × I)) : bracket (diff A) Z * P' = diff A * Z * P' := by
    change (diff A * Z - Z * diff A) * P' = _
    rw [Matrix.sub_mul,Matrix.mul_assoc Z,h,Matrix.mul_zero,sub_zero]
  rw [secondAd,← diff_twice,← diff_bracket,he,Matrix.mul_assoc (diff A) (bracket _ _),he,
    Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem second_adjoint (h : A.IsHermitian) (B : Mat I) :
    secondAd A Bᴴ = (secondAd A B)ᴴ := by
  rw [secondAd,secondAd,bracket_adjoint,bracket_adjoint,h.eq,Virtual.opposite Bᴴ,
    Virtual.opposite _ A,map_neg,neg_neg]

theorem square_back (h : diff A * P' = 0) (ha : A.IsHermitian) (B : Mat I) :
    diff A * diff A * (liftField B)ᴴ * P' = (liftField (secondAd A B))ᴴ * P' := by
  rw [lift_adj,square_transfer h,second_adjoint ha,lift_adj]

end Fermi

end Exciton
