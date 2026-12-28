module

public import Exciton.Carry

/-! Kraus decomposition of all local spin matrix units, including those that change the occupation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Embed Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y Z E : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E]
    {p : X → Z} {g : Net X E} {U : ℝ} {L : Finset X}

theorem basic_ship (hp : Function.Injective p) (A : Mat (Finset X)) :
    Carrier (ship hp (channel A A)) := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  have hw := h.recovers (shipped hp (channel A A))
  have he := faithful h.double hw (h.push (pad _ (channel A A)))
  rw [he,corner,pad,← channel_one,← lace_channel,doubleMap,channel_adjoint,
    channel_mul,channel_mul]
  exact basic _

def ray {I : Type} (A B : Mat I) (i j : I) :=
  Matrix.of fun k l => A k i * conj (B l j)

variable {I : Type} [Fintype I]
theorem ray_sum (A B : Mat I) (x y : I × I) :
    (∑ i, ∑ j, channel (ray A B i j) (ray A B i j)) x y =
    (A*Aᴴ) x.1 x.2 * conj ((B*Bᴴ) y.1 y.2) := by
  simp only [Matrix.sum_apply,channel,kroneckerMap_apply,ray,Matrix.of_apply,
    Matrix.map_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,map_mul,
    starRingEnd_self_apply,map_sum,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem square (h : Connected g U) (i : Magnet.Band L) :
    ∃ A : Mat (Finset X), ∀ x, frame h L x i = (A*Aᴴ) x.1 x.2 := by
  let B : Mat (Finset X) := (dock (X:=X) i.val * h.vec (band_size i) : Matrix (Finset X) (Fixed X i.val) ℂ) * (dock (X:=X) i.val)ᴴ
  have hp : 0 ≤ B := ((h.unit (band_size i)).positive.posSemidef.mul_mul_conjTranspose_same _).nonneg
  have he : (CFC.sqrt B)ᴴ = CFC.sqrt B := (CFC.sqrt_nonneg B).isSelfAdjoint
  refine ⟨CFC.sqrt B,fun x => ?_⟩
  rw [he,CFC.sqrt_mul_sqrt_self B hp]
  change (slot i.val *ᵥ stack (h.vec (band_size i))) x = _
  rw [← dock_slot,channel_stack]
  rfl

theorem atom_ship (hp : Function.Injective p) (h : Connected g U) (i j : Magnet.Band L) :
    Carrier (ship hp (atom h i j)) := by
  obtain ⟨A,ha⟩ := square h i
  obtain ⟨B,hb⟩ := square h j
  have he : atom h i j = ∑ k, ∑ l, channel (ray A B k l) (ray A B k l) := by
    ext x y
    rw [atom,unit_entry,ha,hb,ray_sum]
  rw [he,ship_sum]
  refine all fun k _ => ?_
  rw [ship_sum]
  exact all fun _ _ => basic_ship _ _

variable {T : Type}
theorem local_unit (D : Layout T Z U) (a : T) (i j : D.Spin a) :
    Carrier (D.unit a i j) :=
  atom_ship (D.piece a).injective (D.piece a).positive i j

end Kraus

end Exciton
