module

public import Exciton.TurnNorm
public import Exciton.Rotor

/-! Cancel the first two commutators along the conjugation path without an infinite expansion. -/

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

theorem action_deriv {f : ℝ → Mat I} {t : ℝ} (hf : HasDerivAt f A t) (S : Mat I) :
    HasDerivAt (fun s => actBy (s • S) (f s)) (actBy (t • S) (A + bracket S (f t))) t := by
  have hd := ((hasDerivAt_exp_smul_const S t).fun_mul hf).fun_mul
    (hasDerivAt_exp_smul_const' (-S) t)
  simp only [smul_neg] at hd
  change HasDerivAt _ (actBy (t • S) (A + (S * f t - f t * S))) t
  convert hd using 1
  · rfl
  simp only [actBy,Matrix.add_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]
  abel

def truncPath (S A B : Mat I) (s : ℝ) :=
  (A+B) + (1-s) • (bracket S A + bracket S B) + ((1-s)^2/2) • bracket S (bracket S A)

def tailPath (S A B : Mat I) (s : ℝ) :=
  (1-s) • bracket S (bracket S B) + ((1-s)^2/2) • bracket S (bracket S (bracket S A))

theorem trunc_deriv (S A B : Mat I) (t : ℝ) :
    HasDerivAt (fun s => actBy (s • S) (truncPath S A B s))
      (actBy (t • S) (tailPath S A B t)) t := by
  have h := (hasDerivAt_id' t).const_sub 1
  have hd := ((h.smul_const (bracket S A + bracket S B)).const_add (A+B)).add
    (((h.pow 2).div_const 2).smul_const (bracket S (bracket S A)))
  have hr := action_deriv hd S
  have he : tailPath S A B t = - (1:ℝ) • (bracket S A + bracket S B) +
      ((↑(2:ℕ) * (1-t)^(2-1) * -(1:ℝ)) / 2) • bracket S (bracket S A) +
      bracket S (truncPath S A B t) := by
    simp only [tailPath,truncPath,map_add,bracket_real,smul_add,Nat.cast_ofNat]
    norm_num
    module
  rw [he]
  exact hr

theorem rotated_zero (S A B : Mat I) :
    actBy ((0:ℝ) • S) (truncPath S A B 0) =
      A + linearTerm S A B + secondTerm S A B := by
  simp only [actBy,truncPath,linearTerm,secondTerm,zero_smul,neg_zero,exp_zero,Matrix.one_mul,
    Matrix.mul_one,sub_zero,one_smul,one_pow]
  abel

theorem rotated_one (S A B : Mat I) :
    actBy ((1:ℝ) • S) (truncPath S A B 1) = actBy S (A+B) := by simp [truncPath]


end Virtual

end Exciton
