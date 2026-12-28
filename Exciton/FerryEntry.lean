module

public import Exciton.Ferry

/-! Strictly positive physical pair matrix element between two consecutive local spin levels. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E]
    {p : X → Z} {g : Net X E} {U : ℝ} {L : Finset X}

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
theorem unit_middle {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (W : Matrix I J ℂ) (A : Mat I) (i j k l : J) :
    unitAt W i j * A * unitAt W k l = ((Wᴴ * A * W) j k) • unitAt W i l := by
  ext x y
  simp only [Matrix.mul_apply,unit_entry,Matrix.smul_apply,smul_eq_mul,conjTranspose_apply,
    Complex.star_def,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def portEntry (h : Connected g U) (x : X) (i j : Magnet.Band L) :=
  ((frame h L)ᴴ * ferry x true * frame h L) i j

theorem port_strict (h : Connected g U) (x : X) {i j : Magnet.Band L}
    (he : i.val = j.val+1) : 0 < portEntry h x i j := by
  rcases i with ⟨i,hi⟩
  rcases j with ⟨j,hj⟩
  dsimp at he
  subst i
  have hv : j+1 ≤ Fintype.card X := (mem_Icc.mp hi).2.trans (card_le_univ _)
  have hu : j ≤ Fintype.card X := by omega
  rw [portEntry,Matrix.mul_assoc]
  change 0 < star (slot (j+1) *ᵥ flat (h.vec hv)) ⬝ᵥ
    ferry x true *ᵥ (slot j *ᵥ flat (h.vec hu))
  rw [← dock_slot,← dock_slot,ferry,mulVec_mulVec,channel_mul,plant_up,
    ← plant,plant_inner]
  exact localPair_pos (by omega : j < Fintype.card X) (h.unit hu).positive (h.unit hv).positive x

theorem ferry_unit (h : Connected g U) (x : X) (i j k l : Magnet.Band L) :
    atom h i j * ferry x true * atom h k l =
      portEntry h x j k • atom h i l :=
  unit_middle ..

theorem ferry_reverse (h : Connected g U) (x : X) (i j k l : Magnet.Band L) :
    atom h i j * ferry x false * atom h k l =
      conj (portEntry h x k j) • atom h i l := by
  have hh := congrArg Matrix.conjTranspose (ferry_unit h x l k j i)
  simpa only [atom,conjTranspose_mul,unit_adj,ferry_star,Bool.not_true,conjTranspose_smul,
    Complex.star_def,Matrix.mul_assoc] using hh

end Embed

end Exciton
