module

public import Exciton.TwoTails

/-! Absorb a soft absolute-value penalty using adjacent-sector bounds. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
variable {m n : ℕ} {r ν : ℝ} {f : ℕ → ℝ}

theorem untax (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hs : Real.exp (-ν) * r ≤ 1/2)
    (hu : ∀ i, m ≤ i → f (i+1) ≤ r * f i)
    (hl : ∀ i, i < m → f i ≤ r * f (i+1)) (n : ℕ) :
    ∑ i ∈ range (m+1+n), Real.exp (-(ν * |(i:ℝ) - m|)) * f i ≤
      (1 + 4 * (Real.exp (-ν) * r)) * f m := by
  let g := fun i : ℕ => Real.exp (-(ν * |(i:ℝ)-m|)) * f i
  have hp (i) : 0 ≤ g i := mul_nonneg (Real.exp_pos _).le (hf i)
  have ht (i j : ℕ) (he : |(i:ℝ)-m| = |(j:ℝ)-m|+1) (hi : f i ≤ r * f j) :
      g i ≤ Real.exp (-ν) * r * g j := by
    unfold g
    rw [he,show -(ν * (|(j:ℝ)-m|+1)) = -ν + -(ν * |(j:ℝ)-m|) by ring,Real.exp_add]
    exact (mul_le_mul_of_nonneg_left hi (mul_nonneg (Real.exp_pos (-ν)).le (Real.exp_pos (-(ν * |(j:ℝ)-m|))).le)).trans_eq (by ring)
  have ha (i) (hi : i < m) : g i ≤ Real.exp (-ν)*r*g (i+1) := by
    apply ht _ _ _ (hl _ hi)
    have hi' : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
    rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith : (i:ℝ)-m ≤ 0),
      abs_of_nonpos (by linarith : (i:ℝ)+1-m ≤ 0)]
    ring
  have hb (i) (hi : m ≤ i) : g (i+1) ≤ Real.exp (-ν)*r*g i := by
    apply ht _ _ _ (hu _ hi)
    have hi' : (m:ℝ) ≤ i := by exact_mod_cast hi
    rw [Nat.cast_add,Nat.cast_one,abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+1-m),
      abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)-m)]
    ring
  have he := both_tails hp (by positivity) hs ha hb n
  rwa [show g m = f m by simp [g]] at he

end Defect

end Exciton
