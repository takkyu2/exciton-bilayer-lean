module

public import Exciton.TurnPath

/-! A uniform norm bound on the discarded terms for finite hopping amplitude. -/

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

theorem norm_step (S : Mat I) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖t • S‖ ≤ ‖S‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

theorem tail_norm (S A B : Mat I) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖tailPath S A B t‖ ≤ ‖bracket S (bracket S B)‖ + ‖bracket S (bracket S (bracket S A))‖ := by
  have hh : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have hk : (1-t)^2/2 ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · positivity
    nlinarith [sq_le_sq' (show -1 ≤ 1-t by linarith [ht.2]) hh.2]
  exact (norm_add_le ..).trans (add_le_add (norm_step _ hh) (norm_step _ hk))

theorem action_remainder [Nonempty I] (hs : ‖S‖ ≤ 1) (A B : Mat I) :
    ‖actBy S (A+B) - (A + linearTerm S A B + secondTerm S A B)‖ ≤
      9 * (‖bracket S (bracket S B)‖ + ‖bracket S (bracket S (bracket S A))‖) := by
  let K := 9 * (‖bracket S (bracket S B)‖ + ‖bracket S (bracket S (bracket S A))‖)
  have hn (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖actBy (t • S) (tailPath S A B t)‖ ≤ K :=
    (action_norm ((norm_step S ht).trans hs) _).trans
      (mul_le_mul_of_nonneg_left (tail_norm _ _ _ ht) (by norm_num))
  have hd := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (trunc_deriv S A B t).hasDerivWithinAt) hn (Set.left_mem_Icc.mpr zero_le_one)
      (Set.right_mem_Icc.mpr zero_le_one)
  rw [rotated_one,rotated_zero,sub_zero,norm_one,mul_one] at hd
  exact hd

def cubicBound (S A B : Mat I) :=
  9 * (‖bracket S (bracket S B)‖ + ‖bracket S (bracket S (bracket S A))‖)

theorem real_bracket (S A : Mat I) (t : ℝ) :
    bracket (t • S) A = t • bracket S A := by
  rw [opposite,bracket_real,opposite A S,smul_neg,neg_neg]

theorem linear_scale (S A B : Mat I) (t : ℝ) :
    linearTerm (t • S) A (t • B) = t • linearTerm S A B := by
  rw [linearTerm,linearTerm,real_bracket,smul_add]

theorem quadratic_scale (S A B : Mat I) (t : ℝ) :
    secondTerm (t • S) A (t • B) = t^2 • secondTerm S A B := by
  simp only [secondTerm,real_bracket,bracket_real,smul_add,smul_smul]
  module

theorem cubic [Nonempty I] (A B : Mat I) {t : ℝ} (ht : |t| * ‖S‖ ≤ 1) :
    ‖actBy (t • S) (A + t • B) - (A + t • linearTerm S A B + t^2 • secondTerm S A B)‖ ≤
      cubicBound S A B * |t|^3 := by
  have hs : ‖t • S‖ ≤ 1 := by rwa [norm_smul,Real.norm_eq_abs]
  have he := action_remainder hs A (t • B)
  rw [linear_scale,quadratic_scale] at he
  apply he.trans
  simp only [cubicBound,real_bracket,bracket_real,norm_smul,Real.norm_eq_abs]
  exact le_of_eq (by ring)


end Virtual

end Exciton
