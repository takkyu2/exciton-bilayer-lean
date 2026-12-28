module

public import Exciton.CanonHeat

/-! The physical two-point insertion changes one pair count in each component with opposite signs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {V : Major X Y}

def mark (x : X) (y : Y) :=
  channel (fields X Y (.inl x) * (fields X Y (.inr y))ᴴ)
    (fields X Y (.inl x) * (fields X Y (.inr y))ᴴ)

theorem graded_mark (x : X) (y : Y) : Graded (mark x y) 2 := by
  intro u v
  have he := (fields_car X Y).charge (fees u v) (.inl x) (.inr y)
  change counter X Y u v * _ - _ * counter X Y u v = (u-v) • _ at he
  rw [mark,balance,commutator,he]
  simp only [← Complex.coe_smul,channel_left,channel_right,Complex.conj_ofReal,
    ← add_smul,Int.cast_ofNat,two_mul,Complex.ofReal_add]

theorem mark_full (x y : X) :
    exciton x * (exciton y)ᴴ = channel (singleHop x y) (singleHop x y) := by
  rw [exciton_product]
  change _ = singleHop x y ⊗ₖ bar (singleHop x y)
  rw [bar_hop]

theorem Reorder.mark (hv : Reorder V) (x : X) (y : Y) (r : ℕ) :
    Through (enter V r) (Virtual.mark x y)
      (block r (exciton (Sum.inl x) * (exciton (Sum.inr y))ᴴ)) := by
  let i : X ⊕ Y := Sum.inl x
  let j : X ⊕ Y := Sum.inr y
  have hc : Conserves Finset.card (singleHop i j) := fun _ _ => singleHop_preserves
  have ht : Conserves Magnet.counts (channel (singleHop i j) (singleHop i j)) := hc.cross hc
  have hs : Through (twoLayer V) (Virtual.mark x y) (channel (singleHop i j) (singleHop i j)) :=
    channel_push (hv.hop i j) (hv.hop i j)
  rw [mark_full,enter,Through,← Matrix.mul_assoc,hs,Matrix.mul_assoc,keep_slot ht,Matrix.mul_assoc]

theorem mark_apply (x : X) (y : Y) (M : Mat (Fixed X m)) (Q : Mat (Fixed Y (n+1))) :
    mark x y *ᵥ population M Q =
      weave (plant (pair m x *ᵥ flat M)) (plant ((pair n y)ᴴ *ᵥ flat Q)) := by
  simp only [mark,population,dockPair,fields,Sum.elim_inl,Sum.elim_inr,conjTranspose_kronecker,
    parity_adj,bit_adj,Bool.not_true,mulVec_mulVec,channel_mul,← mul_kronecker_mul,
    Matrix.mul_assoc,dock_sign,Matrix.mul_smul,smul_kronecker,channel_left,channel_right,
    map_pow,map_neg,map_one,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  rw [separate,plant_up,plant_down]


end Virtual

end Exciton
