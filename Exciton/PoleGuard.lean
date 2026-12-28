module

public import Exciton.PoleOdd
public import Exciton.PoleCheck

/-! Odd transfer support and its lower bound for the exact two-island Hamiltonian. -/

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

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


def guardX (X Y : Type) [DecidableEq X] [DecidableEq Y] [Fintype X] :=
  lace (oddPart X) (1:Mat (Fock Y))
def signX (X Y : Type) [DecidableEq X] [DecidableEq Y] [Fintype X] :=
  lace (Embed.mark X) (1:Mat (Fock Y))

theorem guardX_cut (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    Cut (guardX X Y) := by
  constructor
  · simp [IsHermitian,guardX,lace,conjTranspose_submatrix,conjTranspose_kronecker,(odd_cut _).adj.eq]
  rw [guardX,lace_mul,(odd_cut X).square,Matrix.one_mul]

theorem guardX_comm (hg : Proper g) (hf : Proper f) (U : ℝ) :
    Commute (unionH g f U) (guardX X Y) := by
  have hc : Commute (centered g U) (oddPart X) :=
    odd_compatible ((atHalf_conserves hg U).sub ((Conserves.one _).smul _))
  show _ * _ = _ * _
  simp only [union_join hg hf,joined,guardX,Matrix.mul_add,Matrix.add_mul,lace_mul,hc.eq,
    Matrix.mul_one,Matrix.one_mul]

theorem guardX_gap (hg : Proper g) (hf : Proper f) (hu : 0 ≤ U) (ha : 0 ≤ a)
    (h : (U*a) • imbalance X ≤ centered g U) :
    (U*a) • guardX X Y ≤ unionH g f U := by
  have ht := joined_le ((smul_le_smul_of_nonneg_left (odd_cost X) (mul_nonneg hu ha)).trans h)
    (centered_ge f U)
  rw [union_join hg hf]
  apply le_trans _ ht
  rw [joined,lace_real_l,guardX,show lace (1:Mat (Fock X)) (0:Mat (Fock Y)) = 0 by simp [lace],
    add_zero]

omit [Fintype Y] in
theorem signX_adj (X Y : Type) [Fintype X] [DecidableEq X] [DecidableEq Y] :
    (signX X Y).IsHermitian := by
  simp [IsHermitian,signX,lace,conjTranspose_submatrix,conjTranspose_kronecker,Embed.mark_adj.eq]

theorem hop_flip (C : Matrix X Y ℂ) : Flips (signX X Y) (hopIn C) := by
  let S := parity X ⊗ₖ (1:Mat (Finset Y))
  have hs : signX X Y = channel S S := by rw [signX,show channel S S = _ from
    lace_channel (parity X) (parity X) (1:Mat (Finset Y)) 1,channel_one]; rfl
  have he : S * Virtual.bridge C = -(Virtual.bridge C * S) := by
    have hneg (A : Mat (Finset X)) (B : Mat (Finset Y)) :
        (-A) ⊗ₖ B = -(A ⊗ₖ B) := by ext; exact neg_mul ..
    simp only [S,Virtual.bridge,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,Matrix.mul_smul,
      ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,← Matrix.mul_assoc,parity_bit,
      Matrix.neg_mul,hneg,smul_neg,sum_neg_distrib]
  have hn (A B : Mat (Finset X × Finset Y)) : channel (-A) B = -(channel A B) ∧
      channel A (-B) = -(channel A B) := by
    rw [← neg_one_smul ℝ A,← neg_one_smul ℝ B,channel_real_l,channel_real_r,
      neg_one_smul]
    simp
  rw [Flips,hs,hopIn,liftField,Matrix.mul_add,Matrix.add_mul,channel_mul,channel_mul,
    channel_mul,channel_mul,Matrix.mul_one,Matrix.one_mul,he,(hn _ _).1,(hn _ _).2,neg_add]

theorem reverse_flip (C : Matrix X Y ℂ) : Flips (signX X Y) (hopIn C)ᴴ := by
  have ht := hop_flip C
  unfold Flips at ht ⊢
  have he := congrArg Matrix.conjTranspose ht
  rw [conjTranspose_mul,conjTranspose_neg,conjTranspose_mul,(signX_adj _ _).eq] at he
  rw [he,neg_neg]

theorem guardX_action {V F : Mat (Both X Y)}
    (hv : Flips (signX X Y) V) (hf : signX X Y * F = F) :
    guardX X Y * (V*F) = V*F := by
  have hx : guardX X Y = (1/2:ℝ) • (1-signX X Y) := by
    rw [guardX,oddPart,lace_real_l,lace_sub_l,lace_id,signX]
  rw [hx,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,hv,Matrix.neg_mul,
    Matrix.mul_assoc V,hf]
  module

end Fermi

end Exciton
