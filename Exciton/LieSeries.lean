module

public import Exciton.LieAction

/-! The full commutator expansion as a convergent matrix series. -/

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

def nest (S : Mat I) (n : ℕ) (B : Mat I) := (adOp S ^ n) B

def monomial (t : ℝ) (n : ℕ) := t^n / (n.factorial:ℝ)

@[simp] theorem nest_zero (S B : Mat I) : nest S 0 B = B := by rw [nest,pow_zero]; rfl

theorem nest_outer (S B : Mat I) (n : ℕ) :
    nest S (n+1) B = bracket S (nest S n B) := by
  rw [nest,pow_succ',mul_apply_eq_comp]; rfl

theorem nest_inner (S B : Mat I) (n : ℕ) :
    nest S (n+1) B = nest S n (bracket S B) := by
  rw [nest,pow_succ,mul_apply_eq_comp]; rfl

theorem nest_scale (S B : Mat I) (t : ℝ) (n : ℕ) :
    nest (t • S) n B = t^n • nest S n B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nest_outer,nest_outer,ih,real_bracket,bracket_real,smul_smul,pow_succ']

theorem lie_series (S B : Mat I) (t : ℝ) :
    HasSum (fun n => monomial t n • nest S n B) (actBy (t • S) B) := by
  rw [← lie_exp]
  refine (super_exp _ _).congr_fun ?_
  intro n
  symm
  change (n.factorial:ℝ)⁻¹ • nest (t • S) n B = monomial t n • nest S n B
  rw [nest_scale,smul_smul,monomial,div_eq_mul_inv,mul_comm]


end Circuit

end Exciton
