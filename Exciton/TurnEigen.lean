module

public import Exciton.CurrentBound

/-! Exponentiating a charge eigenoperator and moving a rotation across the heat trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
open Weak
variable {t : ℝ} {U Y Δ F : Fin n → Mat I} {D : Fin (n+1) → Mat I}

theorem exp_scalar (z : ℂ) : exp (z • (1 : Mat I)) = Complex.exp z • (1:Mat I) := by
  have he (w : ℂ) : w • (1:Mat I) = diagonal (fun _ => w) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he,he,Cold.exp_entries]

theorem act_eigen {z : ℂ} (h : bracket S A = z • A) (w : ℂ) :
    actBy (w • S) A = Complex.exp (w*z) • A := by
  have ht : Through A S (S + z • 1) := by
    rw [Through,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,add_comm]
    exact sub_eq_iff_eq_add.mp h
  have he := (ht.smul w).exp
  rw [Through,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
    ((Commute.one_right _).smul_right _),exp_scalar,Matrix.mul_smul,Matrix.mul_one] at he
  rw [actBy,he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,turn_inverse,Matrix.mul_one]

theorem act_comm (hc : Commute C S) (ha : Commute C A) :
    Commute C (actBy S A) := (hc.exp_right.mul_right ha).mul_right hc.neg_right.exp_right

theorem act_trace (S A : Mat I) : (actBy S A).trace = A.trace := by
  have ht := turn_inverse (-S)
  rw [neg_neg] at ht
  rw [actBy,trace_mul_cycle,ht,Matrix.one_mul]

theorem act_exp (S A : Mat I) : actBy S (exp A) = exp (actBy S A) := by
  have he : Through (exp S) (actBy S A) A := (turn_slide S A).symm
  rw [actBy,← he.exp,Matrix.mul_assoc,turn_inverse,Matrix.mul_one]


theorem act_add (S A B : Mat I) : actBy S (A+B) = actBy S A + actBy S B := by
  simp [actBy,Matrix.mul_add,Matrix.add_mul]

theorem act_real (S A : Mat I) (x : ℝ) : actBy S (x • A) = x • actBy S A := by
  rw [← Complex.coe_smul,← Complex.coe_smul,act_scale]

theorem act_back (S A : Mat I) : actBy (-S) (actBy S A) = A := by
  have he := turn_inverse (-S)
  rw [neg_neg] at he
  rw [actBy,actBy,neg_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.one_mul,
    Matrix.mul_assoc,he,Matrix.mul_one]

theorem act_sum {E : Type} (S : Mat I) (T : Finset E) (f : E → Mat I) :
    actBy S (∑ i ∈ T, f i) = ∑ i ∈ T, actBy S (f i) := by
  simp only [actBy,Matrix.mul_sum,Matrix.sum_mul]

end Ribbon

end Exciton
