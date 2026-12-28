module

public import Exciton.VirtualSign

/-! Matrix representation of the full intermediate resolvent in a rectangular sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {K N : Mat I} {L M : Mat J} {D : X → Mat I} {F : X → Mat J}
  {A B T : Matrix I J ℂ} {U : ℝ}


def stack (A : Matrix I J ℂ) (ij : I × J) := A ij.1 ij.2

def unst (v : I × J → ℂ) : Matrix I J ℂ := Matrix.of fun i j => v (i,j)

omit [Fintype I] [Fintype J] in
theorem stack_inj : Function.Injective (stack (I := I) (J := J)) :=
  fun _ _ h => Matrix.ext fun i j => congrFun h (i,j)

def channel {I' J' : Type} (A : Matrix I' I ℂ) (B : Matrix J' J ℂ) :=
  A ⊗ₖ B.map (starRingEnd ℂ)

theorem channel_stack {I' J' : Type} (A : Matrix I' I ℂ) (B : Matrix J' J ℂ) (R : Matrix I J ℂ) :
    channel A B *ᵥ stack R = stack (A * R * Bᴴ) := by
  funext ⟨i,j⟩
  simp only [channel,stack,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.map_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable [DecidableEq I] [DecidableEq J]

def intermediate (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J) (U : ℝ) :=
  channel K (1:Mat J) + channel (1:Mat I) L - U • ∑ x, channel (D x) (F x)

theorem intermediate_stack (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (R : Matrix I J ℂ) :
    intermediate K L D F U *ᵥ stack R = stack (loss K L D F U R) := by
  rw [intermediate,sub_mulVec,add_mulVec,smul_mulVec,sum_mulVec]
  simp only [channel_stack,conjTranspose_one,Matrix.mul_one,Matrix.one_mul]
  funext i
  simp only [loss_apply,stack,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply]

theorem Distinguishes.unit (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) : IsUnit (intermediate K L D F U) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w he
  have hx := (hd.invertible hn hm hu).1
    (a₁ := unst v) (a₂ := unst w) (by
      apply stack_inj
      rw [← intermediate_stack,← intermediate_stack]
      exact he)
  exact congrArg stack hx

theorem Distinguishes.inverse (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) :
    (intermediate K L D F U)⁻¹ *ᵥ stack T = stack (solution K L D F U T) := by
  have hv := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hd.unit hn hm hu))
  calc
    _ = (intermediate K L D F U)⁻¹ *ᵥ (intermediate K L D F U *ᵥ
          stack (solution K L D F U T)) := by rw [intermediate_stack,hd.solve hn hm hu]
    _ = _ := by rw [mulVec_mulVec,hv,one_mulVec]


end Virtual

end Exciton
