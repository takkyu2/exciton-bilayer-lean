module

public import Exciton.PushBound

/-! A holomorphic on/off weight on the orthogonal complement of a projection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}

open intervalIntegral Filter

def gate (P : Mat I) (z : ℂ) := P + z • (1-P)

variable {z w : ℂ}

theorem gate_comm (h : Commute P Q) (z w : ℂ) : Commute (gate P z) (gate Q w) := by
  have he : Commute P (gate Q w) := h.add_right (((Commute.one_right P).sub_right h).smul_right w)
  exact he.add_left (((Commute.one_left _).sub_left he).smul_left z)

theorem gate_mul (hp : Cut P) (z w : ℂ) :
    gate P z * gate P w = gate P (z*w) := by
  rw [gate,gate,gate,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,hp.zero,hp.zero',hp.square,
    hp.flip.square,smul_zero,smul_zero,add_zero,zero_add,smul_smul]

theorem gate_cut (hp : Cut P) (z : ℂ) : (gate P z)ᴴ = gate P (star z) := by
  rw [gate,gate,conjTranspose_add,conjTranspose_smul,hp.adj.eq,hp.flip.adj.eq]

theorem gate_norm [Nonempty I] (hp : Cut P) (hz : ‖z‖ ≤ 1) : ‖gate P z‖ ≤ 1 := by
  have ht : (gate P z)ᴴ * gate P z ≤ 1 := by
    rw [gate_cut hp,gate_mul hp,gate,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.coe_smul]
    rw [add_comm,← le_sub_iff_add_le]
    exact smul_le_of_le_one_left hp.flip.ge (pow_le_one₀ (norm_nonneg _) hz)
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg ht
    (posSemidef_conjTranspose_mul_self _).nonneg
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at he
  nlinarith

theorem gate_exp (hp : Cut P) (t : ℝ) : exp (t • (1-P)) = gate P (Real.exp t) := by
  have h₁ : Through P (t • (1-P)) 0 := by
    rw [Through,Matrix.smul_mul,hp.zero',smul_zero,Matrix.mul_zero]
  have h₂ : Through (1-P) (t • (1-P)) (t • 1) := by
    rw [Through,Matrix.smul_mul,hp.flip.square,Matrix.mul_smul,Matrix.mul_one]
  have he := congrArg₂ (· + ·) h₁.exp h₂.exp
  rw [← Matrix.mul_add,add_sub_cancel,Matrix.mul_one,exp_zero,Matrix.mul_one,
    exp_real_one,Matrix.mul_smul,Matrix.mul_one] at he
  rwa [gate,Complex.coe_smul]

end Thermal

end Exciton
