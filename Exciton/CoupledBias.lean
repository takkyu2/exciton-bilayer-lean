module

public import Exciton.CoupledNorm

/-! Exact identity resolving the difference of the two longitudinal spins at nonzero tilt. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

def sumUp (n : ℕ) := leftUp n + rightUp n
def biasZ (n : ℕ) := leftZ n - rightZ n

theorem axis_sum (n : ℕ) : ‖sumUp n‖ ≤ 2*(n+1:ℝ) :=
  (norm_add_le _ _).trans (by linarith [(left_norm n).1,(right_norm n).1])

theorem axis_bias (n : ℕ) : ‖biasZ n‖ ≤ 2*(n+1:ℝ) :=
  (norm_sub_le _ _).trans (by linarith [(left_norm n).2,(right_norm n).2])

theorem bias_identity (n : ℕ) :
    (sumUp n)ᴴ * stepUp n + sumUp n * (stepUp n)ᴴ = -((2:ℝ) • (biasZ n * mag n)) := by
  have h₁ : (leftZ n).IsHermitian := by
    simp [IsHermitian,leftZ,conjTranspose_kronecker,(zed_adj _).eq]
  have h₂ : (rightZ n).IsHermitian := by
    simp [IsHermitian,rightZ,conjTranspose_kronecker,(zed_adj _).eq]
  have h₃ : (leftUp n)ᴴ * rightUp n = rightUp n * (leftUp n)ᴴ := by
    simp only [leftUp,rightUp,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  have h₄ : (rightUp n)ᴴ * leftUp n = leftUp n * (rightUp n)ᴴ := by
    simp only [leftUp,rightUp,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one]
  have h₅ : leftZ n * rightZ n = rightZ n * leftZ n := by
    simp only [leftZ,rightZ,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have he := (single_left n).trans (single_right n).symm
  rw [h₁.eq,h₂.eq] at he
  simp only [sumUp,stepUp,biasZ,mag,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,
    Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,h₃,h₄,h₅,two_smul]
  linear_combination (norm:=abel) he

theorem split_identity (n : ℕ) (v : ℝ) :
    (2*v) • biasZ n =
      -((sumUp n)ᴴ * stepUp n + sumUp n * (stepUp n)ᴴ + (2:ℝ) • biasZ n * drift n v) := by
  rw [bias_identity,drift,Matrix.mul_sub,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one]
  module

end Coupled

end Exciton
