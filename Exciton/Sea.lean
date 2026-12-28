module

public import Exciton.Well
public import Exciton.SpinGreen

/-! Orthogonal projections at zero and at the bottom, without a simple-eigenvalue assumption. -/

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


def nullProj (h : A.IsHermitian) := 1 - green h * A

theorem null_cut (h : A.IsHermitian) : Cut (nullProj h) := by
  have hc : Commute (green h) A := diagFun_commutes h (·⁻¹) (Commute.refl A)
  apply Cut.flip
  exact ⟨by rw [IsHermitian,conjTranspose_mul,h.eq,(green_hermitian _).eq,hc.eq],
    by rw [← Matrix.mul_assoc,green_full]⟩

theorem null_eq (h : A.IsHermitian) : A * nullProj h = 0 := by
  have hc : Commute (green h) A := diagFun_commutes h (·⁻¹) (Commute.refl A)
  rw [nullProj,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,← hc.eq,green_eq,sub_self]

theorem null_apply (h : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = 0) :
    nullProj h *ᵥ v = v := by
  rw [nullProj,sub_mulVec,one_mulVec,← mulVec_mulVec,hv,mulVec_zero,sub_zero]

theorem null_comm (h : A.IsHermitian) (hc : Commute A B) : Commute (nullProj h) B :=
  (Commute.one_left B).sub_left ((diagFun_commutes h (·⁻¹) hc).mul_left hc)

def sea (h : A.IsHermitian) := nullProj (shifted_hermitian h)
theorem sea_cut (h : A.IsHermitian) : Cut (sea h) := null_cut _
theorem sea_eq (h : A.IsHermitian) : Magnet.shifted h * sea h = 0 := null_eq _

theorem sea_comm (h : A.IsHermitian) (hc : Commute A B) : Commute (sea h) B :=
  null_comm _ (hc.sub_left ((Commute.one_left B).smul_left _))

theorem sea_apply (h : A.IsHermitian) {v : I → ℂ} (hv : A *ᵥ v = bottom h • v) :
    sea h *ᵥ v = v :=
  null_apply _ (by rw [Magnet.shifted,sub_mulVec,smul_mulVec,one_mulVec,hv,sub_self])

theorem sea_ne [Nonempty I] (h : A.IsHermitian) : sea h ≠ 0 := by
  obtain ⟨v,hv,he⟩ := choose_ground h
  intro hz
  have ha := sea_apply h he
  rw [hz,zero_mulVec] at ha
  exact hv ha.symm

theorem sea_well [Nonempty I] (h : A.IsHermitian) : ∃ γ, Well (Magnet.shifted h) (sea h) γ := by
  let P := sea h
  have hp : Cut P := sea_cut h
  have ha : (Magnet.shifted h + P).IsHermitian := (shifted_hermitian h).add hp.adj
  have he : Magnet.shifted h * P = 0 := sea_eq h
  have hf : P * Magnet.shifted h = 0 := by
    simpa only [conjTranspose_mul,hp.adj.eq,(shifted_hermitian h).eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose he
  refine ⟨bottom ha,shifted_hermitian h,hp,he,?_,?_⟩
  · obtain ⟨v,hv,ht⟩ := choose_ground ha
    by_contra! hn
    have hz : 0 ≤ Magnet.shifted h + P := add_nonneg (lowest_psd h).nonneg hp.ge
    have hq := (Matrix.nonneg_iff_posSemidef.mp hz).dotProduct_mulVec_nonneg v
    rw [ht,dotProduct_smul] at hq
    have hb := le_antisymm hn (nonneg_of_mul_nonneg_left
      (show 0 ≤ bottom ha * (star v ⬝ᵥ v).re by
        simpa only [Complex.smul_re,smul_eq_mul] using (Complex.nonneg_iff.mp hq).1)
      (weight_pos hv))
    rw [hb,zero_smul] at ht
    have hu := congrArg (P *ᵥ ·) ht
    rw [mulVec_mulVec,Matrix.mul_add,hf,zero_add,hp.square,mulVec_zero] at hu
    rw [add_mulVec,hu,add_zero] at ht
    exact hv ((null_apply (shifted_hermitian h) ht).symm.trans hu)
  have ht := (lowest_psd ha).conjTranspose_mul_mul_same (1-P)
  have hu : (1-P) * (Magnet.shifted h + P) = Magnet.shifted h := by
    rw [Matrix.mul_add,hp.zero',add_zero,Matrix.sub_mul,Matrix.one_mul,hf,sub_zero]
  rw [hp.flip.adj.eq,Matrix.mul_sub (1-P) (Magnet.shifted h + P),hu,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hp.flip.square,Matrix.mul_sub,Matrix.mul_one,he,sub_zero] at ht
  exact Matrix.le_iff.mpr ht

end Fermi

end Exciton
