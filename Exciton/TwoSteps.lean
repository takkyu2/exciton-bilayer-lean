module

public import Exciton.Mediator

/-! The negative off-diagonal matrix element has the full intermediate inverse in each time ordering. -/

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

def sequenceAB (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (T : Matrix I J ℂ) : Matrix (I × I) (J × J) ℂ :=
  channel (1:Mat I) T * (intermediate K L D F U)⁻¹ * channel T (1:Mat J)

def sequenceBA (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (T : Matrix I J ℂ) : Matrix (I × I) (J × J) ℂ :=
  channel T (1:Mat I) * (intermediate L K F D U)⁻¹ * channel (1:Mat J) T

def second (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (T : Matrix I J ℂ) := -(sequenceAB K L D F U T + sequenceBA K L D F U T)

theorem Distinguishes.forward (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) :
    sequenceAB K L D F U T *ᵥ flat M = flat (solution K L D F U (T*M) * Tᴴ) := by
  rw [sequenceAB,← mulVec_mulVec,← mulVec_mulVec]
  change _ *ᵥ (_ *ᵥ (channel T (1:Mat J) *ᵥ stack M)) = _
  rw [channel_stack,conjTranspose_one,Matrix.mul_one,hd.inverse hn hm hu,channel_stack,
    Matrix.one_mul]
  rfl

theorem Distinguishes.backward (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) :
    sequenceBA K L D F U T *ᵥ flat M = flat (T * (solution K L D F U (T*M))ᴴ) := by
  have hh := hd.rev hn hm
  have he : (solution K L D F U (T*M))ᴴ = solution L K F D U (M*Tᴴ) := by
    apply hh.unique hm hn hu
    rw [← loss_adj,hd.solve hn hm hu,conjTranspose_mul,hm.positive.isHermitian.eq]
  rw [sequenceBA,← mulVec_mulVec,← mulVec_mulVec,he]
  change _ *ᵥ (_ *ᵥ (channel (1:Mat J) T *ᵥ stack M)) = _
  rw [channel_stack,Matrix.one_mul,hh.inverse hm hn hu,channel_stack,conjTranspose_one,
    Matrix.mul_one]
  rfl

theorem Distinguishes.element (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) :
    star (flat N) ⬝ᵥ second K L D F U T *ᵥ flat M = -coefficient K L D F U N M T := by
  rw [second,neg_mulVec,add_mulVec,hd.forward hn hm hu,hd.backward hn hm hu,
    dotProduct_neg,add_comm,← flat_add,flat_product,hn.positive.isHermitian.eq]
  rfl

theorem Distinguishes.negative (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (ht : T ≠ 0) :
    star (flat N) ⬝ᵥ second K L D F U T *ᵥ flat M < 0 := by
  rw [hd.element hn hm hu]; exact neg_neg_of_pos (hd.sign hn hm hu ht)


end Virtual

end Exciton
