module

public import Exciton.ChannelRules

/-! Exact compression of two forward hops through the inverse on the full one-particle intermediate space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J H X : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype X]
  [DecidableEq I] [DecidableEq J] [DecidableEq H]
  {A Z : Mat H} {S : X → Mat H} {K N : Mat I} {L M : Mat J}
  {D : X → Mat I} {F : X → Mat J} {T : Matrix I J ℂ} {U : ℝ}
  {V : Matrix H I ℂ} {W : Matrix H J ℂ}

def liftField (Z : Mat H) := channel Z (1:Mat H) + channel (1:Mat H) Z

structure Passage (Z : Mat H) (V : Matrix H I ℂ) (W : Matrix H J ℂ)
    (T : Matrix I J ℂ) : Prop where
  left : Vᴴ * V = 1
  right : Wᴴ * W = 1
  disjoint : Vᴴ * W = 0
  forward : Z*W = V*T
  back : Vᴴ*Z = T*Wᴴ


theorem Passage.start (h : Passage Z V W T) :
    liftField Z * channel W W =
      channel V W * channel T (1:Mat J) + channel W V * channel (1:Mat J) T := by
  rw [liftField,Matrix.add_mul]
  simp only [channel_mul,Matrix.one_mul,Matrix.mul_one,h.forward]

theorem Passage.stop (h : Passage Z V W T) :
    (channel V V)ᴴ * liftField Z =
      channel T (1:Mat I) * (channel W V)ᴴ + channel (1:Mat I) T * (channel V W)ᴴ := by
  rw [liftField,Matrix.mul_add]
  simp only [channel_adjoint,channel_mul,Matrix.one_mul,Matrix.mul_one,h.back]

omit [DecidableEq H] in
theorem Passage.uncross (h : Passage Z V W T) : (channel V W)ᴴ * channel W V = 0 := by
  rw [channel_adjoint,channel_mul,h.disjoint]
  ext; simp [channel,kroneckerMap_apply]

omit [DecidableEq H] in
theorem Passage.crossrev (h : Passage Z V W T) : (channel W V)ᴴ * channel V W = 0 := by
  simpa using congrArg Matrix.conjTranspose h.uncross

theorem Passage.from_left (h : Passage Z V W T) :
    (channel V V)ᴴ * liftField Z * channel V W = channel (1:Mat I) T := by
  rw [h.stop,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.crossrev,
    channel_orth h.left h.right,Matrix.mul_one,Matrix.mul_zero,zero_add]

theorem Passage.from_right (h : Passage Z V W T) :
    (channel V V)ᴴ * liftField Z * channel W V = channel T (1:Mat I) := by
  rw [h.stop,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,h.uncross,
    channel_orth h.right h.left,Matrix.mul_one,Matrix.mul_zero,add_zero]

def advance (B : Mat (H × H)) (Z : Mat H) := -(liftField Z * B * liftField Z)

theorem Passage.compress {B : Mat (H × H)} {C : Mat (I × J)} {D : Mat (J × I)}
    (h : Passage Z V W T) (hc : Through (channel V W) B C) (hd : Through (channel W V) B D) :
    (channel V V)ᴴ * advance B Z * channel W W =
      -(channel (1:Mat I) T * C * channel T (1:Mat J) +
        channel T (1:Mat I) * D * channel (1:Mat J) T) := by
  rw [advance,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    h.start,Matrix.mul_add,← Matrix.mul_assoc B,hc,← Matrix.mul_assoc B,hd,
    Matrix.mul_add,Matrix.mul_add]
  simp only [← Matrix.mul_assoc,h.from_left,h.from_right]

theorem Passage.project (h : Passage Z V W T) (ha : (intermediate A A S S U).IsHermitian)
    (hv : Through V A K) (hw : Through W A L) (hp : ∀ x, Through V (S x) (D x))
    (hq : ∀ x, Through W (S x) (F x)) (hd : Distinguishes D F)
    (hn : Rest K D U N) (hm : Rest L F U M) (hu : 0 < U) :
    (channel V V)ᴴ * advance (green ha) Z * channel W W = second K L D F U T :=
  h.compress (green_on ha (intermediate_push hv hw hp hq U) (hd.unit hn hm hu))
    (green_on ha (intermediate_push hw hv hq hp U) ((hd.rev hn hm).unit hm hn hu))


end Virtual

end Exciton
