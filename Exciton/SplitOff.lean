module

public import Exciton.CutPenalty

/-! Iterate deletion and restoration at a cost exponentially small in the single-island gap. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}

structure SplitOff (A B P : Mat I) (x z : ℝ) : Prop where
  full : A.IsHermitian
  free : B.IsHermitian
  cut : Cut P
  active : Commute A P
  inactive : Commute B P
  upper : ∃ G, (1-P)*G = 0 ∧ A + x • (1-P) ≤ B + G + z • (1:Mat I)
  lower : ∃ H, P*H = 0 ∧ B ≤ A + H + z • (1:Mat I)

theorem SplitOff.compare (h : SplitOff A B P x z) (hq : Cut Q) (ha : Commute A Q)
    (hb : Commute B Q) (hp : Commute Q P) (hk : 0 ≤ d)
    (hr : massOf Q B ≤ d * massOf (Q*P) B) :
    massOf Q A ≤ (1 + d * Real.exp (2*z-x)) * massOf (Q*P) A := by
  have hc := hq.joint h.cut hp
  have hf := hq.joint h.cut.flip ((Commute.one_right _).sub_right hp)
  obtain ⟨G,hg,hu⟩ := h.upper
  obtain ⟨H,hh,hl⟩ := h.lower
  have him := charge_high hf h.full (ha.mul_right ((Commute.one_right _).sub_right h.active))
    (hb.mul_right ((Commute.one_right _).sub_right h.inactive)) hu
    (by rw [Matrix.mul_assoc,h.cut.flip.square]) (by rw [Matrix.mul_assoc,hg,Matrix.mul_zero])
  have he := fill_low hc h.free (ha.mul_right h.active) (hb.mul_right h.inactive) hl
    (by rw [Matrix.mul_assoc,hh,Matrix.mul_zero])
  have ht : massOf (Q*(1-P)) B ≤ massOf Q B := by
    rw [mass_split Q P B]
    exact le_add_of_nonneg_left (mass_ge hc h.free)
  rw [mass_split Q P A,add_mul,one_mul]
  refine add_le_add le_rfl (him.trans ?_)
  refine (mul_le_mul_of_nonneg_left ((ht.trans hr).trans
    (mul_le_mul_of_nonneg_left he hk)) (Real.exp_pos _).le).trans_eq ?_
  rw [show 2*z-x=z-x+z by ring,Real.exp_add]
  ring


end Defect

end Exciton
