module

public import Exciton.Energy

/-! Number, chemical potential, and strong-bond Hamiltonian in the excitation occupation basis. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

def countOp (d : Pairing X) (b : Bool) := ∑ x, step d x x b
def atomic (d : Pairing X) (b : Bool) := (∑ x, hopping d x b) + potential d • countOp d b
def freeGen (d : Pairing X) : Mat (Space X) := diagonal fun s => -(energy d s:ℂ)

theorem count_diag (d : Pairing X) (b : Bool) : countOp d b = diagonal (fun s =>
    (headCount d : ℂ) + (read b (qsum d s) : ℂ)) := by
  rw [countOp,sum_occ]
  ext s t
  rw [Matrix.sum_apply,diagonal_apply]
  by_cases he : s = t
  · subst t
    have h : (headCount d : ℂ) = ∑ x, if d.high x = false then (1:ℂ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,headCount,occupied]
    rw [ite_eq_left rfl,h,read_qsum,rawCount,Int.cast_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    by_cases hs : (x,b) ∈ s <;> cases hx : d.high x <;> simp [occup_apply,hx,hs,dir]
  simp [occup_apply,he]

def subEnergy (d : Pairing X) (s : Space X) (b : Bool) :=
  ∑ x, if (x,b) ∈ s then cost d x else 0

theorem atomic_diag (d : Pairing X) (b : Bool) : atomic d b = diagonal (fun s =>
    (refEnergy d : ℂ) - (subEnergy d s b : ℂ)) := by
  rw [atomic,countOp,sum_hop,sum_occ,Finset.smul_sum]
  ext s t
  rw [Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply,diagonal_apply]
  by_cases he : s = t
  · subst t
    rw [ite_eq_left rfl,refEnergy,occupied,sum_filter,subEnergy,Nat.cast_sum,Nat.cast_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul,occup_apply]
    by_cases hx : d.mate x = x
    · by_cases hs : (x,b) ∈ s <;> cases hd : d.dilute <;>
        simp [cost,potential,signWeight,hx,d.fixed x hx,hs,hd]
    by_cases hs : (x,b) ∈ s <;> cases h : d.high x <;> cases hd : d.dilute <;>
      norm_num [cost,potential,signWeight,hx,h,hs,hd]
  simp [Matrix.smul_apply,occup_apply,he]

theorem energy_split (d : Pairing X) (s : Space X) :
    energy d s = subEnergy d s false + subEnergy d s true := by
  rw [energy,← show univ.filter (fun u => u ∈ s) = s by simp,sum_filter,Fintype.sum_prod_type,
    subEnergy,subEnergy,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by simp [add_comm]

theorem atomic_sum (d : Pairing X) : atomic d false + atomic d true =
    (2 * (refEnergy d:ℂ)) • (1 : Mat (Space X)) + freeGen d := by
  rw [atomic_diag,atomic_diag]
  ext s t
  by_cases h : s = t
  · subst t
    simp [freeGen,energy_split]
    ring
  simp [freeGen,h]

omit [Fintype X] in
theorem gap (d : Pairing X) (s : Space X) (hs : s ≠ ∅) :
    1 ≤ energy d s ∧ mass (qsum d s) ≤ energy d s := by
  have h := (energy_bounds d s).1
  exact ⟨(card_pos.mpr (nonempty_iff_ne_empty.mpr hs)).trans_le h,(mass_le d s).trans h⟩

end Orbital
end Exciton
