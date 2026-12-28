module

public import Exciton.LocalComm

/-! The doubled parity changes the sign of a crossing bilayer bond, in either direction. -/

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

theorem flip_lift (h : Flips S A) : Flips (doubled S) (liftField A) := by
  have hl (B : Mat (Finset Z)) : channel (-B) S = -(channel B S) := by
    ext; simp [channel]
  have hr (B : Mat (Finset Z)) : channel S (-B) = -(channel S B) := by
    ext; simp [channel]
  rw [Flips,doubled,liftField,Matrix.mul_add,Matrix.add_mul,channel_mul,channel_mul,
    channel_mul,channel_mul,h,Matrix.one_mul,Matrix.mul_one,hl,hr,neg_add]

namespace Signs
variable (h : Signs D S)
include h

theorem hermitian : (doubled S).IsHermitian := by rw [IsHermitian,doubled,channel_adjoint,h.adj.eq]

theorem on_site (z : Z) : Commute (doubled S) (siteOp z) := by
  have ht : Commute S (singleHop z z) := by
    by_cases hz : D z
    · exact even (h.inside _ _ hz) (h.inside _ _ hz)
    exact (h.outside _ _ hz).mul_right (h.outside _ _ hz)
  exact chan_rep ht ht

theorem same (he : D z ↔ D z') : Commute (doubled S) (bondOp z z') := by
  have ht : Commute S (singleHop z z') := by
    by_cases hz : D z
    · exact even (h.inside _ _ hz) (h.inside _ _ (he.mp hz))
    exact (h.outside _ _ hz).mul_right (h.outside _ _ (mt he.mpr hz))
  exact chan_lift ht ht

theorem enter (ha : D z) (hb : ¬D z') : Flips (doubled S) (bondOp z z') :=
  flip_lift ((h.inside _ _ ha).mul_right (h.outside _ _ hb))

theorem leave (ha : ¬D z) (hb : D z') : Flips (doubled S) (bondOp z z') :=
  flip_lift ((h.inside _ _ hb).mul_left (h.outside _ _ ha))

end Signs


end Embed

end Exciton
