module

public import Exciton.SpectralFloor

/-! Reduced inverse at the exact ground energy, including all charged intermediate states. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {W : Matrix J I ℂ} {hv : V.IsHermitian}

def reduced (hv : V.IsHermitian) (W : Matrix J I ℂ) := (plusFloor hv W)⁻¹ - W * Wᴴ

variable [Nonempty J]

theorem FloorSpace.reduced_adj (h : FloorSpace hv W) : (reduced hv W).IsHermitian := by
  simp [IsHermitian,reduced,h.strict.inv.isHermitian.eq]

theorem FloorSpace.inv_on (h : FloorSpace hv W) : (plusFloor hv W)⁻¹ * W = W := by
  have ht := nonsing_inv_mul_cancel_left (plusFloor hv W) W
    ((isUnit_iff_isUnit_det _).mp h.strict.isUnit)
  rwa [h.plus] at ht

theorem FloorSpace.reduced_null (h : FloorSpace hv W) : reduced hv W * W = 0 := by
  rw [reduced,Matrix.sub_mul,h.inv_on,Matrix.mul_assoc,h.orth,Matrix.mul_one,sub_self]

theorem FloorSpace.reduced_id (h : FloorSpace hv W) :
    shifted hv * reduced hv W = 1 - W * Wᴴ := by
  have he : reduced hv W * plusFloor hv W = 1 - W * Wᴴ := by
    rw [reduced,Matrix.sub_mul,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h.strict.isUnit)]
    have ht : Wᴴ * plusFloor hv W = Wᴴ := by
      simpa only [conjTranspose_mul,(plusFloor_hermitian hv W).eq] using
        congrArg Matrix.conjTranspose h.plus
    rw [Matrix.mul_assoc,ht]
  rw [plusFloor,Matrix.mul_add,← Matrix.mul_assoc,h.reduced_null,Matrix.zero_mul,add_zero] at he
  simpa only [conjTranspose_mul,h.reduced_adj.eq,(shifted_hermitian hv).eq,
    conjTranspose_sub,conjTranspose_one,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose he

theorem FloorSpace.reduced_positive (h : FloorSpace hv W) : (reduced hv W).PosSemidef := by
  have ht := (lowest_psd hv).conjTranspose_mul_mul_same (reduced hv W)
  change ((reduced hv W)ᴴ * shifted hv * reduced hv W).PosSemidef at ht
  rwa [h.reduced_adj.eq,Matrix.mul_assoc,h.reduced_id,Matrix.mul_sub,mul_one,
    ← Matrix.mul_assoc,h.reduced_null,Matrix.zero_mul,sub_zero] at ht

theorem FloorSpace.reduced_strict (h : FloorSpace hv W)
    (hn : v ≠ 0) (hor : Wᴴ *ᵥ v = 0) : 0 < star v ⬝ᵥ reduced hv W *ᵥ v := by
  have ht := h.strict.inv.dotProduct_mulVec_pos hn
  rwa [reduced,sub_mulVec,← mulVec_mulVec,hor,mulVec_zero,sub_zero]

omit [Nonempty J] in
theorem FloorSpace.factors (h : FloorSpace hv W) {D : Mat J} (hc : Commute V D) :
    Commute (W * Wᴴ) D := by
  have aux (B : Mat J) (hb : Commute V B) : W * Wᴴ * (B * W) = B * W := by
    have ht : V * (B * W) = bottom hv • (B * W) := by
      rw [← Matrix.mul_assoc,hb.eq,Matrix.mul_assoc,h.first,Matrix.mul_smul]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply h.spans
    rw [mulVec_mulVec,ht,smul_mulVec]
  have hc' : Commute V Dᴴ := by
    simpa only [Commute,SemiconjBy,conjTranspose_mul,hv.eq] using congrArg Matrix.conjTranspose hc.eq.symm
  have hl := aux D hc
  have hr := congrArg Matrix.conjTranspose (aux Dᴴ hc')
  simp only [conjTranspose_mul,conjTranspose_conjTranspose] at hr
  rw [Commute,SemiconjBy]
  calc
    _ = W * (Wᴴ * D) := Matrix.mul_assoc _ _ _
    _ = W * (Wᴴ * D * (W * Wᴴ)) := by rw [hr]
    _ = W * Wᴴ * (D * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hl,Matrix.mul_assoc]

theorem FloorSpace.reduced_commutes (h : FloorSpace hv W) {D : Mat J} (hc : Commute V D) :
    Commute (reduced hv W) D := by
  have hf := h.factors hc
  have ht : Commute (plusFloor hv W) D :=
    (hc.sub_left ((Commute.one_left D).smul_left (bottom hv))).add_left hf
  have hi : Commute (plusFloor hv W)⁻¹ D := by
    apply h.strict.isUnit.mul_left_cancel
    have hm := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.strict.isUnit)
    rw [← Matrix.mul_assoc,hm,one_mul,← Matrix.mul_assoc,ht.eq,Matrix.mul_assoc,hm,mul_one]
  exact hi.sub_left hf

end Magnet

end Exciton
