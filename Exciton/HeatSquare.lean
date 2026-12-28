module

public import Exciton.LocalTurn

/-! Contraction of the exact finite-dimensional heat evolution, including nonnormal generators. -/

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

def squareHeat (A : Mat I) (t : ℝ) := (exp (t • A))ᴴ * exp (t • A)

def squareSpeed (A : Mat I) (t : ℝ) := (exp (t • A))ᴴ * (Aᴴ+A) * exp (t • A)

theorem square_deriv (A : Mat I) (t : ℝ) :
    HasDerivAt (squareHeat A) (squareSpeed A t) t := by
  have hd := hasDerivAt_exp_smul_const' A t
  simpa only [squareHeat,squareSpeed,Matrix.mul_add,Matrix.add_mul,star_eq_conjTranspose,
    conjTranspose_mul,Matrix.mul_assoc] using! hd.star.fun_mul hd

theorem contractive (ha : Aᴴ + A ≤ 0) : (exp A)ᴴ * exp A ≤ 1 := by
  have hc : Continuous (squareSpeed A) := by
    unfold squareSpeed
    simp only [← star_eq_conjTranspose]
    fun_prop
  have he := integral_eq_sub_of_hasDerivAt (fun t _ => square_deriv A t)
    (hc.intervalIntegrable (0:ℝ) 1)
  have hn (t : ℝ) : squareSpeed A t ≤ 0 := by
    have hh := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr ha)
    have hb := (hh.conjTranspose_mul_mul_same (exp (t • A))).nonneg
    rwa [Matrix.mul_neg,Matrix.neg_mul,neg_nonneg] at hb
  rw [integral_of_le zero_le_one] at he
  have ht := MeasureTheory.integral_nonpos (μ := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1))
    (f := squareSpeed A) hn
  rw [he,squareHeat,squareHeat,one_smul,zero_smul,exp_zero,conjTranspose_one,Matrix.one_mul,
    sub_nonpos] at ht
  exact ht

theorem exp_contracts [Nonempty I] (ha : Aᴴ + A ≤ 0) : ‖exp A‖ ≤ 1 := by
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg (contractive ha)
    (posSemidef_conjTranspose_mul_self _).nonneg
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at he
  nlinarith

theorem exp_real_one (t : ℝ) : exp (t • (1:Mat I)) = (Real.exp t) • (1:Mat I) := by
  rw [← Complex.coe_smul,← Complex.coe_smul (Real.exp t),Complex.ofReal_exp,
    smul_one_eq_diagonal,smul_one_eq_diagonal,exp_entries]


end Virtual

end Exciton
