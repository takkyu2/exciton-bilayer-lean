module

public import Exciton.LocalTurn

/-! Identify the exponential of the commutator map with the conjugation on the many-body space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

abbrev Super (I : Type) [Fintype I] [DecidableEq I] := Mat I →L[ℂ] Mat I

def leftOp (S : Mat I) : Super I :=
  LinearMap.toContinuousLinearMap ⟨⟨fun X => S * X,fun _ _ => Matrix.mul_add ..⟩,
    fun _ _ => Matrix.mul_smul ..⟩

def rightOp (S : Mat I) : Super I :=
  LinearMap.toContinuousLinearMap ⟨⟨fun X => X * S,fun _ _ => Matrix.add_mul ..⟩,
    fun _ _ => Matrix.smul_mul ..⟩

def adOp (S : Mat I) : Super I := (bracket S).toContinuousLinearMap

theorem super_exp (L : Super I) (A : Mat I) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • ((L^n) A)) (exp L A) := by
  let f := ContinuousLinearMap.apply ℂ (Mat I) A
  have ht := (expSeries_hasSum_exp (𝕂:=ℝ) L).map f.toAddMonoidHom f.continuous
  simp only [expSeries_apply_eq] at ht
  exact ht

theorem left_pow (S B : Mat I) (n : ℕ) : (leftOp S ^ n) B = S^n * B := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,ih,Matrix.mul_assoc]; rfl

theorem right_pow (S B : Mat I) (n : ℕ) : (rightOp S ^ n) B = B * S^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.mul_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ,mul_apply_eq_comp,ih,← Matrix.mul_assoc]; rfl

theorem left_exp (S B : Mat I) : exp (leftOp S) B = exp S * B := by
  have ht := (expSeries_hasSum_exp (𝕂:=ℝ) S).mul_right B
  apply (super_exp _ _).unique
  simpa only [expSeries_apply_eq,Matrix.smul_mul,left_pow] using ht

theorem right_exp (S B : Mat I) : exp (rightOp S) B = B * exp S := by
  have ht := (expSeries_hasSum_exp (𝕂:=ℝ) S).mul_left B
  apply (super_exp _ _).unique
  simpa only [expSeries_apply_eq,Matrix.mul_smul,right_pow] using ht

theorem lie_exp (S B : Mat I) : exp (adOp S) B = actBy S B := by
  have he : adOp S = leftOp S + rightOp (-S) := by
    apply ContinuousLinearMap.ext
    intro X
    change S*X-X*S = S*X+X*(-S)
    rw [Matrix.mul_neg,sub_eq_add_neg]
  have hc : Commute (leftOp S) (rightOp (-S)) := by
    apply ContinuousLinearMap.ext
    intro X
    exact (Matrix.mul_assoc S X (-S)).symm
  let _ := NormedAlgebra.restrictScalars ℚ ℂ (Super I)
  have hh : exp (leftOp S + rightOp (-S)) = exp (leftOp S) * exp (rightOp (-S)) :=
    NormedSpace.exp_add_of_commute (𝔸:=Super I) hc
  rw [he,hh,mul_apply_eq_comp,left_exp,right_exp,actBy,
    Matrix.mul_assoc]


end Circuit

end Exciton
