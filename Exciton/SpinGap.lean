module

public import Exciton.ClosedExchange
public import Exciton.InverseFloor

/-! A gap formulation that composes without choosing a basis of excited levels. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

structure Gapped (A : Mat I) (W : Matrix I J ℂ) (γ : ℝ) : Prop where
  adj : A.IsHermitian
  orth : Wᴴ * W = 1
  low : A * W = 0
  pos : 0 < γ
  gap : (A - γ • (1 - W * Wᴴ)).PosSemidef

theorem single_gap [Nonempty I] {ha : A.IsHermitian} (h : FloorSpace ha W) :
    Gapped (Magnet.shifted ha) W (bandGap ha W) :=
  ⟨shifted_hermitian ha,h.orth,h.killed,h.gap_pos,h.gap⟩

theorem Gapped.proj (h : Gapped A W γ) : (W * Wᴴ) * (W * Wᴴ) = W * Wᴴ := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,h.orth,Matrix.one_mul]

theorem Gapped.compl (h : Gapped A W γ) :
    (1 - W * Wᴴ) * (1 - W * Wᴴ) = 1 - W * Wᴴ := by
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.proj,sub_self,sub_zero]

theorem Gapped.compl_ge (h : Gapped A W γ) : (1 - W * Wᴴ).PosSemidef := by
  have ht := posSemidef_self_mul_conjTranspose (1-W*Wᴴ)
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose,h.compl] at ht
  exact ht

theorem Gapped.at_least (h : Gapped A W γ) (hρ : ρ ≤ γ) :
    (A - ρ • (1 - W * Wᴴ)).PosSemidef := by
  have ht := h.gap.add (h.compl_ge.smul (sub_nonneg.mpr hρ))
  rw [sub_smul,← add_sub_assoc,sub_add_cancel] at ht
  exact ht

theorem Gapped.nonneg (h : Gapped A W γ) : A.PosSemidef := by
  simpa using h.at_least h.pos.le

theorem Gapped.spans (h : Gapped A W γ) {u : I → ℂ} (hu : A *ᵥ u = 0) :
    (W * Wᴴ) *ᵥ u = u := by
  have ht := h.gap.dotProduct_mulVec_nonneg u
  rw [sub_mulVec,hu,zero_sub,dotProduct_neg,smul_mulVec,dotProduct_smul,← Complex.coe_smul,
    smul_eq_mul,neg_nonneg] at ht
  have hs := h.compl_ge.dotProduct_mulVec_nonneg u
  have hz := le_antisymm ht (mul_nonneg (by exact_mod_cast h.pos.le) hs)
  have he := h.compl_ge.dotProduct_mulVec_zero_iff.mp
    ((mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr h.pos.ne'))
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at he
  exact he.symm


end Virtual

end Exciton
