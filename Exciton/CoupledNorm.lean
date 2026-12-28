module

public import Exciton.CoupledError

/-! Uniform operator norms from the one-spin sum of squares. -/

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

def ceiling (n : ℕ) : ℝ := n*(n+2:ℝ)/2

theorem ceiling_eq (n : ℕ) : (ceiling n:ℂ) = height n + height n := by
  unfold ceiling height
  push_cast
  ring

theorem single_left (n : ℕ) :
    (leftUp n)ᴴ*leftUp n + leftUp n*(leftUp n)ᴴ +
      ((leftZ n)ᴴ*leftZ n + (leftZ n)ᴴ*leftZ n) = ceiling n • (1:Mat (Pair n)) := by
  rw [← Complex.coe_smul,ceiling_eq]
  simp only [leftUp,leftZ,conjTranspose_kronecker,(zed_adj n).eq,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,raise_lower,lower_raise,kron_sub_left,add_kronecker,
    smul_kronecker,one_kronecker_one,add_smul]
  abel

theorem single_right (n : ℕ) :
    (rightUp n)ᴴ*rightUp n + rightUp n*(rightUp n)ᴴ +
      ((rightZ n)ᴴ*rightZ n + (rightZ n)ᴴ*rightZ n) = ceiling n • (1:Mat (Pair n)) := by
  rw [← Complex.coe_smul,ceiling_eq]
  simp only [rightUp,rightZ,conjTranspose_kronecker,(zed_adj n).eq,conjTranspose_one,
    ← mul_kronecker_mul,Matrix.one_mul,raise_lower,lower_raise,kron_sub_right,kronecker_add,
    kronecker_smul,one_kronecker_one,add_smul]
  abel

theorem cap [Nonempty I] (he : Aᴴ*A + A*Aᴴ + (Bᴴ*B + Bᴴ*B) = ceiling n • (1:Mat I)) :
    ‖A‖ ≤ n+1 ∧ ‖B‖ ≤ n+1 := by
  have hp : 0 ≤ Aᴴ*A := (posSemidef_conjTranspose_mul_self _).nonneg
  have hq : 0 ≤ A*Aᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  have hr : 0 ≤ Bᴴ*B := (posSemidef_conjTranspose_mul_self _).nonneg
  have ht (C : Mat I) (h : Cᴴ*C ≤ ceiling n • (1:Mat I)) : ‖C‖ ≤ n+1 := by
    have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg h
      (posSemidef_conjTranspose_mul_self _).nonneg
    rw [l2_opNorm_conjTranspose_mul_self,norm_smul,norm_one,mul_one,ceiling,
      Real.norm_of_nonneg (by positivity)] at hh
    nlinarith
  rw [← he] at ht
  exact ⟨ht A ((le_add_of_nonneg_right hq).trans (le_add_of_nonneg_right (add_nonneg hr hr))),
    ht B ((le_add_of_nonneg_right hr).trans (le_add_of_nonneg_left (add_nonneg hp hq)))⟩

theorem left_norm (n : ℕ) : ‖leftUp n‖ ≤ n+1 ∧ ‖leftZ n‖ ≤ n+1 :=
  cap (single_left n)

theorem right_norm (n : ℕ) : ‖rightUp n‖ ≤ n+1 ∧ ‖rightZ n‖ ≤ n+1 :=
  cap (single_right n)

end Coupled

end Exciton
