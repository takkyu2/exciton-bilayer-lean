module

public import Exciton.Sea
public import Exciton.HopLie

/-! A strictly lowering mode annihilates the entire sea. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


theorem lower_sea [Nonempty I] (h : A.IsHermitian) (hc : bracket A C = a • C) (ha : a < 0) :
    C * sea h = 0 := by
  have hc' : A*C - C*A = a • C := hc
  have ht : Magnet.shifted h * C - C * Magnet.shifted h = a • C := by
    rw [Magnet.shifted,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right,hc']
  have he := congrArg (· * sea h) ht
  rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,sea_eq,Matrix.mul_zero,
    sub_zero,Matrix.smul_mul] at he
  let D := C * sea h
  have hu : 0 ≤ Dᴴ * Magnet.shifted h * D :=
    ((lowest_psd h).conjTranspose_mul_mul_same D).nonneg
  have hv : Magnet.shifted h * D = a • D := he
  rw [Matrix.mul_assoc,hv,Matrix.mul_smul] at hu
  have hw := le_antisymm (smul_nonpos_of_nonpos_of_nonneg ha.le
    (posSemidef_conjTranspose_mul_self D).nonneg) hu
  exact Matrix.conjTranspose_mul_self_eq_zero.mp ((smul_eq_zero.mp hw).resolve_left ha.ne)

theorem raise_sea [Nonempty I] (h : A.IsHermitian) (hc : bracket A C = a • C) (ha : 0 < a) :
    Cᴴ * sea h = 0 := by
  have hc' : A*C - C*A = a • C := hc
  apply lower_sea h _ (neg_neg_of_pos ha)
  have ht := congrArg Matrix.conjTranspose hc'
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,h.eq,
    conjTranspose_smul,star_trivial] at ht
  change A*Cᴴ - Cᴴ*A = _
  rw [neg_smul,← ht,neg_sub]

end Fermi

end Exciton
