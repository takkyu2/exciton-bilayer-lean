module

public import Exciton.LieSeries

/-! A single series in the local first order term and the hopping, omitting the extensive zeroth order. -/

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
variable {E : Type} [Fintype E] {R V F : E → Mat I}

theorem nest_add (S A B : Mat I) (n : ℕ) :
    nest S n (A+B) = nest S n A + nest S n B := by
  rw [nest,map_add]; rfl

theorem nest_real (S A : Mat I) (n : ℕ) (t : ℝ) :
    nest S n (t • A) = t • nest S n A := by
  rw [← Complex.coe_smul,← Complex.coe_smul,nest,map_smul]; rfl

theorem lie_tail (S A : Mat I) (t : ℝ) :
    HasSum (fun n => monomial t (n+1) • nest S n (bracket S A)) (actBy (t • S) A - A) := by
  simp_rw [← nest_inner]
  rw [hasSum_nat_add_iff (f:=fun n => monomial t n • nest S n A) 1]
  simpa [monomial] using lie_series S A t

def piece (S B D : Mat I) (t : ℝ) (n : ℕ) :=
  monomial t (n+1) • nest S n ((n:ℝ) • B + D)

theorem lie_piece (S A B : Mat I) (t : ℝ) :
    HasSum (piece S B (linearTerm S A B) t) (actBy (t • S) (A+t • B) - A) := by
  have ht := (lie_tail S A t).add ((lie_series S B t).const_smul t)
  rw [actBy,actBy,← Matrix.smul_mul,← Matrix.mul_smul,sub_add_eq_add_sub,
    ← Matrix.add_mul,← Matrix.mul_add] at ht
  apply ht.congr_fun
  intro n
  simp only [piece,linearTerm,nest_add,nest_real,smul_add,smul_smul]
  have he : monomial t (n+1) * n + monomial t (n+1) = t * monomial t n := by
    rw [monomial,monomial,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    field_simp
  rw [← he]; module


end Circuit

end Exciton
