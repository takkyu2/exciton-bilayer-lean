module

public import Exciton.ThermalTangent

/-! Bound the weighted tangent error by the commutator in the original sector. -/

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
open Cold

theorem mass_symm (ha : A.IsHermitian) (B : Mat I) :
    massOf (symmPart B) A = massOf B A := by
  have he : (exp A * Bᴴ).trace.re = (exp A * B).trace.re := by
    rw [Matrix.trace_mul_comm,← (exp_positive ha).isHermitian.eq,← conjTranspose_mul,
      trace_conjTranspose,Complex.star_def,Complex.conj_re,(exp_positive ha).isHermitian.eq]
  rw [massOf,symmPart,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,
    trace_smul,trace_smul,Complex.add_re,Complex.smul_re,Complex.smul_re,
    smul_eq_mul,smul_eq_mul,he,massOf]
  ring

theorem mass_norm (ha : A.IsHermitian) (hp : Cut P) (hb : ‖B‖ ≤ b) :
    -(b * massOf P A) ≤ massOf (P * B * P) A := by
  have hh := (negative_control hb).conjTranspose_mul_mul_same P
  rw [hp.adj.eq,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,hp.square,← symm_sandwich hp.adj] at hh
  have ht := (Magnet.positive_trace (exp_positive ha).posSemidef hh).1
  rw [Matrix.mul_add,trace_add,Complex.add_re,Matrix.mul_smul,trace_smul,Complex.smul_re,
    smul_eq_mul] at ht
  rw [← mass_symm ha (P*B*P),neg_le_iff_add_nonneg,add_comm]
  exact ht

theorem mass_range (ha : A.IsHermitian) (hq : Cut Q) (hb : ‖B‖ ≤ 1) (hr : Q*B=B) :
    massOf (B*Bᴴ) A ≤ massOf Q A := by
  have hn : ‖-(B*Bᴴ)‖ ≤ 1 := by
    rw [norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans (by
      rwa [show Bᴴ = star B from rfl,norm_star]))
  have hh : Bᴴ * Q = Bᴴ := by
    simpa only [conjTranspose_mul,hq.adj.eq] using congrArg Matrix.conjTranspose hr
  have ht := mass_norm ha hq hn
  rw [Matrix.mul_neg,Matrix.neg_mul,← Matrix.mul_assoc,hr,Matrix.mul_assoc,hh,one_mul,
    massOf,massOf,Matrix.mul_neg,trace_neg,Complex.neg_re,neg_le_neg_iff] at ht
  exact ht

end Defect

end Exciton
