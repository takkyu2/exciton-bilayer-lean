module

public import Exciton.LocalCore

/-! Commutation rules for physical bilinears on separated fermion supports. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {S T A B : Mat (Finset Z)} {D : Z → Prop} {W : Mat (Fock Z)}

omit [DecidableEq Z] in
theorem chan_comm (ha : Commute S A) (hb : Commute T B) :
    Commute (channel S T) (channel A B) := by
  show _ * _ = _ * _
  rw [channel_mul,channel_mul,ha.eq,hb.eq]

theorem chan_lift (ha : Commute S A) (hb : Commute T A) :
    Commute (channel S T) (liftField A) :=
  (chan_comm ha (.one_right _)).add_right (chan_comm (.one_right _) hb)

theorem lift_lift (ha : Commute S A) : Commute (liftField S) (liftField A) :=
  (chan_lift ha (.one_left _)).add_left (chan_lift (.one_left _) ha)

theorem chan_rep (ha : Commute S A) (hb : Commute T A) :
    Commute (channel S T) (repulsion A) :=
  ((chan_lift ha hb).smul_right _).sub_right (chan_comm ha hb)

theorem lift_rep (ha : Commute S A) : Commute (liftField S) (repulsion A) :=
  (chan_rep ha (.one_left _)).add_left (chan_rep (.one_left _) ha)

theorem rep_rep (ha : Commute S A) : Commute (repulsion S) (repulsion A) :=
  ((lift_rep ha).smul_left _).sub_left (chan_rep ha ha)

omit [DecidableEq Z] in
theorem even (ha : Flips S A) (hb : Flips S B) : Commute S (A*B) := by
  show _ * _ = _ * _
  rw [← Matrix.mul_assoc,show S*A = -(A*S) from ha,Matrix.neg_mul,Matrix.mul_assoc,
    show S*B = -(B*S) from hb,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem hop_bit {a : Z} (ha : a ≠ z) (hb : a ≠ z') (b : Bool) :
    Commute (bit a b) (singleHop z z') :=
  even (eq_neg_of_add_eq_zero_left (bit_cross ha b true))
    (eq_neg_of_add_eq_zero_left (bit_cross hb b false))

theorem hop_hop {a b : Z} (h₁ : a ≠ z) (h₂ : a ≠ z') (h₃ : b ≠ z) (h₄ : b ≠ z') :
    Commute (singleHop a b) (singleHop z z') :=
  (hop_bit h₁ h₂ _).mul_left (hop_bit h₃ h₄ _)


end Embed

end Exciton
