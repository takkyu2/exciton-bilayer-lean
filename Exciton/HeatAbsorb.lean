module

public import Exciton.HeatSeparate

/-! The first-order term acts entirely in the excited space and consumes at most half its gap. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

def outside (W : Matrix I J ℂ) := 1-W*Wᴴ

omit [Fintype I] [DecidableEq J] in
theorem outside_adj (W : Matrix I J ℂ) : (outside W).IsHermitian := by
  simp [outside,IsHermitian]

theorem outside_low (h : Wᴴ * W = 1) : outside W * W = 0 := by
  rw [outside,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one,sub_self]

theorem outside_high (h : Wᴴ * W = 1) : Wᴴ * outside W = 0 := by
  simpa only [conjTranspose_mul,(outside_adj W).eq,conjTranspose_zero]
    using congrArg Matrix.conjTranspose (outside_low h)

omit [Fintype I] [DecidableEq I] in
theorem symm_self (ha : A.IsHermitian) : symmPart A = A := by
  rw [symmPart,ha.eq]; module

omit [DecidableEq I] in
theorem symm_sandwich (hp : P.IsHermitian) (B : Mat I) :
    symmPart (P*B*P) = P * symmPart B * P := by
  simp only [symmPart,conjTranspose_mul,hp.eq,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem negative_control (hb : ‖B‖ ≤ b) : (b • (1:Mat I) + symmPart B).PosSemidef := by
  have ht := Matrix.le_iff.mp (Growth.norm (show ‖-B‖ ≤ b by rwa [norm_neg]))
  have he : symmPart (-B) = -symmPart B := by
    simp only [symmPart,conjTranspose_neg,smul_neg,neg_add]
  rwa [he,sub_neg_eq_add] at ht

theorem Gapped.absorb (h : Gapped A W γ) (hb : ‖B‖ ≤ γ/2) :
    (γ/2) • outside W ≤ symmPart (A + outside W * B * outside W) := by
  have ht := (negative_control hb).conjTranspose_mul_mul_same (outside W)
  have he : outside W * outside W = outside W := h.compl
  rw [(outside_adj W).eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,he] at ht
  rw [symm_add,symm_self h.adj,symm_sandwich (outside_adj _),Matrix.le_iff]
  have hx : (A - γ • outside W).PosSemidef := h.gap
  convert hx.add ht using 1
  module


end Virtual

end Exciton
