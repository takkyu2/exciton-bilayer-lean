module

public import Exciton.PoleRank
public import Exciton.TreeWitness

/-! Uniform leakage of a ground column from the filled sea, and bounds for compressed expectations. -/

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


variable {W D T S R V F : Mat I} {c r ε : ℝ}
open Embed

theorem spill (hp : Cut P) (hw : Cut W) (hn : ‖W‖ = 1)
    (hz : A * W = 0) (hr : 0 < r) (hc : 0 < c)
    (he : r • (1-P) - (c*U^2) • (1:Mat I) ≤ A) :
    r * ‖(1-P)*W‖ ^ 2 ≤ c * U^2 := by
  have ht := cut_mono hw he
  rw [Matrix.mul_assoc W A,hz,Matrix.mul_zero,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,hw.square,sub_nonpos] at ht
  have hh : ((1-P)*W)ᴴ * ((1-P)*W) = W * (1-P) * W := by
    rw [conjTranspose_mul,hw.adj.eq,hp.flip.adj.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc W _ (1-P),hp.flip.square]
  rw [← hh] at ht
  have h := CStarAlgebra.norm_le_norm_of_le_of_nonneg ht
    (smul_nonneg hr.le (posSemidef_conjTranspose_mul_self _).nonneg)
  rwa [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (show 0 ≤ c*U^2 by positivity),l2_opNorm_conjTranspose_mul_self,hn,
    mul_one,← sq] at h

theorem compressed_error (hp : Cut P) (hw : Cut W) (hn : ‖W‖ = 1)
    (he : W * P * A * P * W = a • (W * P * W)) :
    ‖W * A * W - a • W‖ ≤ 2 * ‖A - a • (1:Mat I)‖ * ‖(1-P)*W‖ := by
  let B := A - a • (1:Mat I)
  have hh : W*P*B*P*W = 0 := by
    unfold B
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,he,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_assoc W P P,hp.square,sub_self]
  have hd : W*A*W - a • W = W*B*((1-P)*W) + ((1-P)*W)ᴴ*B*(P*W) := by
    rw [conjTranspose_mul,hw.adj.eq,hp.flip.adj.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub W (1:Mat I),Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.sub_mul,Matrix.mul_assoc (W*P*B) P W |>.symm,hh,sub_zero,sub_add_cancel]
    unfold B
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.smul_mul,hw.square]
  rw [hd]
  apply le_trans (norm_add_le ..)
  have hl := (norm_mul_le (W*B) ((1-P)*W)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le ..) (norm_nonneg _))
  have hr := (norm_mul_le (((1-P)*W)ᴴ*B) (P*W)).trans
    (mul_le_mul (norm_mul_le ..) (norm_mul_le ..) (norm_nonneg _) (by positivity))
  rw [hn,one_mul] at hl
  rw [l2_opNorm_conjTranspose,hn,mul_one] at hr
  have h := hr.trans (mul_le_of_le_one_right (by positivity) hp.norm_le)
  change _ ≤ 2 * ‖B‖ * _
  linarith

end Fermi

end Exciton
