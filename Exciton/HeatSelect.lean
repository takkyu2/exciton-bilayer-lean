module

public import Exciton.SpinTransfer

/-! Lower bounds from exact subspaces of a conserved sector and their orthogonal remainders. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Circuit
open scoped MatrixOrder
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}

theorem partial_trace (hw : Wᴴ * W = 1) (ha : Commute A (W*Wᴴ)) (β : ℝ) :
    sumHeat β (corner W A) = (exp ((-β) • A) * (W*Wᴴ)).trace.re := by
  have he := ((close hw ha).real (-β)).exp
  rw [sumHeat,← closed hw he,corner,Matrix.mul_assoc,Matrix.trace_mul_comm,
    Matrix.mul_assoc]

omit [DecidableEq I] in
theorem in_sector (hw : Wᴴ * W = 1) (hp : Cut P) (hs : W*Wᴴ*P = P) :
    Cut (W*Wᴴ-P) := by
  have ht : P * (W*Wᴴ) = P := by
    simpa only [conjTranspose_mul,hp.adj.eq,conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hs
  refine ⟨by rw [IsHermitian,conjTranspose_sub,conjTranspose_mul,hp.adj.eq,
    conjTranspose_conjTranspose],?_⟩
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ht,hp.square,sub_self,sub_zero,hs,
    Matrix.mul_assoc W,← Matrix.mul_assoc Wᴴ W,hw,Matrix.one_mul]

theorem subspace_le (hw : Wᴴ * W = 1) (ha : Commute A (W*Wᴴ)) (hm : A.IsHermitian)
    (hp : Cut P) (hs : W*Wᴴ*P = P) (β : ℝ) :
    (exp ((-β) • A)*P).trace.re ≤ sumHeat β (corner W A) := by
  have hn := (Magnet.positive_trace (exp_positive (hm.smul (k:=-β)
    (by simp [IsSelfAdjoint]))).posSemidef (Matrix.nonneg_iff_posSemidef.mp
      (in_sector hw hp hs).ge)).1
  rw [partial_trace hw ha]
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at hn
  exact sub_nonneg.mp hn


end Embed

end Exciton
