module

public import Exciton.SeaField
public import Exciton.SpinProfile

/-! From the full one-body field to canonical polarization of the extremal state. -/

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

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


open Embed
variable {c ε : ℝ} {u : Magnet.Band L}

theorem relay_lift (m : ℕ) (x : X) : relay m x x = liftField (O m x x) := by
  have ho : bar (O m x x) = O m x x := by
    ext i j
    simp only [bar_apply,O_diag,diagonal_apply]
    split_ifs <;> simp
  change _ = O m x x ⊗ₖ bar (1 : Mat (Fixed X m)) + (1 : Mat (Fixed X m)) ⊗ₖ bar (O m x x)
  rw [ho,bar_one]
  rfl

theorem longitudinal_slot (x : X) (m : ℕ) :
    (slot (X:=X) m)ᴴ * longitudinal x * (slot (X:=X) m) = polar m x := by
  have ht : singleHop x x * dock m = dock m * O m x x := dock_number x x m
  have hu : (slot (X:=X) m)ᴴ * (slot (X:=X) m) = 1 := by
    rw [← dock_slot,channel_adjoint,channel_mul,dock_unit,channel_one]
  have he : liftField (singleHop x x) * slot (X:=X) m = slot (X:=X) m * liftField (O m x x) := by
    simp only [liftField,← dock_slot,Matrix.add_mul,Matrix.mul_add,channel_mul,
      Matrix.mul_one,Matrix.one_mul,ht]
  rw [longitudinal,Matrix.mul_assoc,Matrix.sub_mul,he,Matrix.one_mul,Matrix.mul_sub,
    ← Matrix.mul_assoc,hu,Matrix.one_mul,polar,relay_lift]

theorem col_polar (h : Connected g U) (u : Magnet.Band L) (x : X) :
    ((frame h L)ᴴ * longitudinal x * frame h L) u u =
    polarization (h.vec (band_size u)) x := by
  rw [Matrix.mul_assoc]
  change ((frame h L)ᴴ *ᵥ (longitudinal x *ᵥ (slot u.val *ᵥ flat (h.vec (band_size u))))) u = _
  rw [frame_coefficient,polarization,mulVec_mulVec,mulVec_mulVec,
    longitudinal_slot]

theorem polar_spill (h : Connected g U) (hs : Alternating g L) (hr : Minimal g L)
    (hx : Lᶜ.card ≤ L.card) (x : X) :
    ‖polarization (h.vec (card_le_univ L)) x - weightAt g x‖ ≤
      2 * ‖longitudinal x - weightAt g x • (1:Mat (Fock X))‖ *
        ‖(1-both g)*unitAt (frame h L) (north hx) (north hx)‖ := by
  have he := compressed_error (both_cut g) (rank_cut (frame_unit h L) (north hx))
    (rank_norm (frame_unit h L) (north hx)) (col_squeeze h hs hr hx x)
  have hh := rank_eval (frame_unit h L) (north hx) (longitudinal x) 1 (weightAt g x)
  rw [one_smul,Complex.ofReal_one,one_mul,col_polar] at hh
  rw [hh] at he
  exact he

end Fermi

end Exciton
