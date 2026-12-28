module

public import Exciton.SpinSquares

/-! The antiferromagnetic exchange with aligned transverse signs is a shifted total spin square. -/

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

def leftZ (n : ℕ) := zed n ⊗ₖ (1 : Mat (At n))
def rightZ (n : ℕ) := (1 : Mat (At n)) ⊗ₖ zed n
def leftUp (n : ℕ) := raise n ⊗ₖ (1 : Mat (At n))
def rightUp (n : ℕ) := (1 : Mat (At n)) ⊗ₖ raise n
def mag (n : ℕ) := leftZ n + rightZ n
def stepUp (n : ℕ) := leftUp n - rightUp n
def cas (n : ℕ) := (stepUp n)ᴴ * stepUp n + mag n * mag n + mag n
def diagonalPart (n : ℕ) := zed n ⊗ₖ zed n + zed n ⊗ₖ zed n
def hoppingPart (n : ℕ) := raise n ⊗ₖ (raise n)ᴴ
def exchange (n : ℕ) := diagonalPart n - hoppingPart n - (hoppingPart n)ᴴ

theorem mag_adj (n : ℕ) : (mag n).IsHermitian := by
  simp [IsHermitian,mag,leftZ,rightZ,conjTranspose_kronecker,(zed_adj n).eq]

theorem cas_adj (n : ℕ) : (cas n).IsHermitian := by
  simp [IsHermitian,cas,conjTranspose_mul,(mag_adj n).eq]

theorem step_grade (n : ℕ) :
    mag n * stepUp n = stepUp n * mag n + stepUp n := by
  simp only [stepUp,mag,leftZ,rightZ,leftUp,rightUp,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,rise_grade,add_kronecker,kronecker_add]
  abel

theorem cas_exchange (n : ℕ) :
    cas n = (height n + height n) • (1 : Mat (Pair n)) + exchange n := by
  simp only [cas,exchange,hoppingPart,diagonalPart,stepUp,mag,leftZ,rightZ,leftUp,rightUp,
    conjTranspose_sub,conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,raise_lower,kron_sub_left,kron_sub_right,
    smul_kronecker,kronecker_smul,one_kronecker_one,add_smul]
  abel

theorem cas_back (n : ℕ) :
    cas n = stepUp n * (stepUp n)ᴴ + mag n * mag n - mag n := by
  rw [cas_exchange]
  simp only [exchange,hoppingPart,diagonalPart,stepUp,mag,leftZ,rightZ,leftUp,rightUp,
    conjTranspose_sub,conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,lower_raise,add_kronecker,kronecker_add,kron_sub_left,kron_sub_right,
    smul_kronecker,kronecker_smul,one_kronecker_one,add_smul]
  abel

end Coupled

end Exciton
