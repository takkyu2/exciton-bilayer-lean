module

public import Exciton.TurnBound

/-! Norm control on observables when undoing the similarity transformation. -/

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

theorem invert_turn (S A : Mat I) : actBy (-S) (actBy S A) = A := by
  have he := turn_inverse (-S)
  rw [neg_neg] at he
  rw [actBy,actBy,neg_neg,Matrix.mul_assoc (exp (-S)) _ (exp S),
    Matrix.mul_assoc _ (exp (-S)),he,Matrix.mul_one,← Matrix.mul_assoc,
    he,Matrix.one_mul]

theorem turn_exp (S A : Mat I) : exp (actBy S A) = actBy S (exp A) := by
  have he := turn_inverse (-S)
  rw [neg_neg] at he
  have ht : Through (exp S) (actBy S A) A := by
    rw [Through,actBy,Matrix.mul_assoc,he,Matrix.mul_one]
  conv => rhs; unfold actBy
  rw [← ht.exp,Matrix.mul_assoc,turn_inverse,Matrix.mul_one]

theorem turn_scale (S A : Mat I) (a : ℝ) :
    exp (a • actBy S A) = actBy S (exp (a • A)) := by
  rw [← turn_exp,actBy,actBy,Matrix.mul_smul,Matrix.smul_mul]

theorem turn_delta [Nonempty I] (hs : ‖S‖ ≤ 1) (A B : Mat I) :
    ‖actBy S A - actBy S B‖ ≤ 9 * ‖A-B‖ := by
  have he := action_norm hs (A-B)
  rw [actBy,Matrix.mul_sub,Matrix.sub_mul] at he
  exact he

theorem turn_linear [Nonempty I] (hs : ‖S‖ ≤ 1) (A : Mat I) :
    ‖actBy S A - A‖ ≤ 18 * ‖S‖ * ‖A‖ := by
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖actBy (t • S) (bracket S A)‖ ≤ 9 * ‖bracket S A‖ :=
    action_norm ((norm_step S ht).trans hs) _
  have hd (t : ℝ) : HasDerivAt (fun s => actBy (s • S) A)
      (actBy (t • S) (bracket S A)) t := by
    simpa only [zero_add] using action_deriv (hasDerivAt_const t A) S
  have he := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hn (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
  rw [zero_smul,one_smul,show actBy 0 A = A by simp [actBy],sub_zero,norm_one,mul_one] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (norm_bracket S A) (by norm_num : (0:ℝ) ≤ 9)).trans
    (le_of_eq (by ring)))


end Virtual

end Exciton
