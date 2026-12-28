module

public import Exciton.CancelFaults

/-! Extend step estimates in an interval to the whole particle axis using an entropy bound outside. -/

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

variable {m n l r : ℕ} {f : ℕ → ℝ}

theorem inside_walk (hl : l ≤ m) (hr : m ≤ r)
    (hs : ∀ n, m ≤ n → n+1 ≤ r → f (n+1) ≤ Real.exp x * f n)
    (ht : ∀ n, n < m → l ≤ n → f n ≤ Real.exp x * f (n+1))
    (hn : l ≤ n ∧ n ≤ r) :
    f n ≤ Real.exp (x * |(n:ℝ) - m|) * f m := by
  rcases le_total m n with h|h
  · induction n,h using Nat.le_induction with
    | base => simp
    | succ n he ih =>
      refine (hs n he hn.2).trans ((mul_le_mul_of_nonneg_left
        (ih (by omega)) (Real.exp_pos _).le).trans_eq ?_)
      have ha : (m:ℝ) ≤ n := by exact_mod_cast he
      rw [Nat.cast_add,Nat.cast_one,abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-m),
        abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)+1-m),← mul_assoc,← Real.exp_add]
      ring_nf
  induction h using Nat.decreasingInduction with
  | self => simp
  | of_succ n he ih =>
    refine (ht n he hn.1).trans ((mul_le_mul_of_nonneg_left
      (ih (by omega)) (Real.exp_pos _).le).trans_eq ?_)
    have ha : (n:ℝ)+1 ≤ m := by exact_mod_cast he
    rw [Nat.cast_add,Nat.cast_one,abs_of_nonpos (by linarith : (n:ℝ)+1-m ≤ 0),
      abs_of_nonpos (by linarith : (n:ℝ)-m ≤ 0),← mul_assoc,← Real.exp_add]
    ring_nf

theorem far_walk {p N : ℕ} (hy : 0 ≤ y) (hx : p*y ≤ x)
    (hl : N ≤ p*(m-l)) (hr : N ≤ p*(r-m)) (hm : 1 ≤ f m)
    (hu : f n ≤ Real.exp (N*y)) (hn : ¬(l ≤ n ∧ n ≤ r)) :
    f n ≤ Real.exp (x*|(n:ℝ)-m|)*f m := by
  have hs : (N:ℝ) ≤ p*|(n:ℝ)-m| := by
    push Not at hn
    by_cases hc : n < l
    · by_cases hm' : l ≤ m
      · have he : (m:ℝ)-(l:ℝ) ≤ |(n:ℝ)-m| := by
          have : (n:ℝ) < l := by exact_mod_cast hc
          linarith [neg_le_abs ((n:ℝ)-m)]
        exact le_trans (by rw [← Nat.cast_sub hm']; exact_mod_cast hl)
          (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p))
      rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at hl
      simp [Nat.eq_zero_of_le_zero hl]; positivity
    have hh := hn (le_of_not_gt hc)
    by_cases hm' : m ≤ r
    · have he : (r:ℝ)-m ≤ |(n:ℝ)-m| := by
        have : (r:ℝ) < n := by exact_mod_cast hh
        linarith [le_abs_self ((n:ℝ)-m)]
      exact le_trans (by rw [← Nat.cast_sub hm']; exact_mod_cast hr)
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg p))
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at hr
    simp [Nat.eq_zero_of_le_zero hr]; positivity
  refine hu.trans (le_trans (Real.exp_le_exp.mpr ?_) (le_mul_of_one_le_right
    (Real.exp_pos _).le hm))
  exact (mul_le_mul_of_nonneg_right hs hy).trans
    (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

end Thermal

end Exciton
