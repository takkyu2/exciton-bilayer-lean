module

public import Exciton.CurrentIdentity

/-! Strict positivity of the sum of the two possible time orderings. -/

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

def solution (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (R : Matrix I J ℂ) := Function.invFun (loss K L D F U) R

def coefficient (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (N : Mat I) (M : Mat J) (T : Matrix I J ℂ) :=
  pairing N T (solution K L D F U (T*M))

theorem Distinguishes.solve (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (T : Matrix I J ℂ) :
    loss K L D F U (solution K L D F U T) = T :=
  Function.invFun_eq ((hd.invertible hn hm hu).2 T)

theorem Distinguishes.unique (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (he : loss K L D F U B = T) :
    B = solution K L D F U T :=
  (hd.invertible hn hm hu).1 (he.trans (hd.solve hn hm hu T).symm)

theorem Distinguishes.sign (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) (hu : 0 < U) (ht : T ≠ 0) :
    0 < coefficient K L D F U N M T := by
  have he := hd.solve hn hm hu (T*M)
  apply hd.positive hn hm hu _ he
  intro hz
  rw [hz,map_zero] at he
  apply ht
  rw [← Matrix.mul_one T,← mul_nonsing_inv M ((isUnit_iff_isUnit_det _).mp hm.positive.isUnit),
    ← Matrix.mul_assoc,← he,Matrix.zero_mul]

omit [DecidableEq I] [DecidableEq J] in
theorem Distinguishes.rev (hd : Distinguishes D F) (hn : Rest K D U N)
    (hm : Rest L F U M) : Distinguishes F D := by
  intro A he
  have ht (x) : jump D F Aᴴ x = 0 := by
    have hh := congrArg Matrix.conjTranspose (he x)
    rw [jump,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,(hn.probes _).eq,
      (hm.probes _).eq,conjTranspose_zero] at hh
    rw [jump,← neg_sub,hh,neg_zero]
  simpa using congrArg Matrix.conjTranspose (hd Aᴴ ht)


end Virtual

end Exciton
