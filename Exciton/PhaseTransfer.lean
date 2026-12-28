module

public import Exciton.TwoSteps
public import Exciton.Contacts

/-! Separate electron and physical second-layer phases, with both time orderings. -/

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

variable [DecidableEq I] [DecidableEq J]

def phased (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J) (U : ℝ)
    (S T : Matrix I J ℂ) : Matrix (I × I) (J × J) ℂ :=
  -(channel (1:Mat I) T * (intermediate K L D F U)⁻¹ * channel S (1:Mat J) +
    channel S (1:Mat I) * (intermediate L K F D U)⁻¹ * channel (1:Mat J) T)

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem channel_left {I' J' : Type} (A : Matrix I' I ℂ) (B : Matrix J' J ℂ) (z : ℂ) :
    channel (z • A) B = z • channel A B := by rw [channel,channel,smul_kronecker]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem channel_right {I' J' : Type} (A : Matrix I' I ℂ) (B : Matrix J' J ℂ) (z : ℂ) :
    channel A (z • B) = conj z • channel A B := by
  ext
  simp [channel,kroneckerMap_apply,Matrix.map_apply,mul_left_comm]

theorem phased_eq (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (T : Matrix I J ℂ) (z w : ℂ) :
    phased K L D F U (z • T) (w • T) = (z*conj w) • second K L D F U T := by
  simp only [phased,channel_left,channel_right,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    second,sequenceAB,sequenceBA,smul_neg,smul_add,mul_comm (conj w)]

theorem Distinguishes.angle (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) (z w : ℂ) :
    star (flat N) ⬝ᵥ phased K L D F U (z • T) (w • T) *ᵥ flat M =
      -(z * conj w * coefficient K L D F U N M T) := by
  rw [phased_eq,smul_mulVec,dotProduct_smul,smul_eq_mul,hd.element hn hm hu,mul_neg]


end Virtual

end Exciton
