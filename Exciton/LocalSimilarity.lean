module

public import Exciton.PushBound

/-! Simple algebra for moving weights and their restriction to individual contacts. -/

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

theorem moving_linear (H : Mat I) : ∃ L : Mat I →ₗ[ℝ] Mat I, ∀ X, L X = actBy H X :=
  ⟨{ toFun := actBy H
     map_add' := fun A B => by simp [actBy,Matrix.mul_add,Matrix.add_mul]
     map_smul' := fun a A => by simp [actBy] }, fun _ => rfl⟩

theorem act_trivial (h : Commute S A) : actBy S A = A := by
  have he := (show Through A S S from h.eq).exp
  rw [actBy,he,Matrix.mul_assoc,turn_inverse,Matrix.mul_one]

theorem act_extend (hc : Commute S H) (h : Commute H A) :
    actBy (S + H) A = actBy S A := by
  rw [actBy,Matrix.exp_add_of_commute _ _ hc,neg_add,add_comm (-S),
    Matrix.exp_add_of_commute _ _ hc.symm.neg_left.neg_right,Matrix.mul_assoc (exp S),
    ← Matrix.mul_assoc _ (exp (-H)) (exp (-S)),Matrix.mul_assoc (exp S)]
  exact congrArg (actBy S) (act_trivial h)

theorem act_zero (h : Commute S P) (hz : P * A * P = 0) :
    P * actBy S A * P = 0 := by
  have he := act_trivial h
  calc
    _ = actBy S (P*A*P) := by rw [actBy_prod,actBy_prod,he]
    _ = 0 := by simp [hz,actBy]

theorem act_scale (S A : Mat I) (z : ℂ) : actBy S (z • A) = z • actBy S A := by
  rw [actBy,actBy,Matrix.mul_smul,Matrix.smul_mul]

theorem act_bound [Nonempty I] (hs : ‖S‖ ≤ a) (ha : ‖A‖ ≤ b) :
    ‖actBy S A‖ ≤ Real.exp (2*a) * b := by
  have he := (exp_norm S).trans (Real.exp_le_exp.mpr hs)
  have hn := (exp_norm (-S)).trans (Real.exp_le_exp.mpr ((norm_neg _).le.trans hs))
  refine (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans
    (mul_le_mul he ha (norm_nonneg _) (Real.exp_pos _).le)) hn (norm_nonneg _)
      (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans ha))).trans_eq ?_)
  rw [two_mul,Real.exp_add]
  ring

end Thermal

end Exciton
