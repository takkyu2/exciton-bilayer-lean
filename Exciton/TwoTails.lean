module

public import Exciton.CrossMass

/-! Summation of a weighted trace from both directions at an interior particle count. -/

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
variable {m n : ℕ} {r : ℝ} {f : ℕ → ℝ}

theorem left_tail (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (hle : ∀ i, i < m → f i ≤ r * f (i+1)) :
    ∑ i ∈ range m, f i ≤ 2*r*f m := by
  induction m with
  | zero => rw [sum_range_zero]; exact mul_nonneg (by positivity) (hf _)
  | succ m ih =>
    rw [sum_range_succ]
    have hh := ih fun i hi => hle i (by omega)
    have hh' := mul_le_mul_of_nonneg_right hs (hf m)
    linarith only [hh,hh',hle m m.lt_succ_self]

theorem right_tail (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (hle : ∀ i, m ≤ i → f (i+1) ≤ r * f i) (n : ℕ) :
    ∑ i ∈ range n, f (m+1+i) ≤ 2*r*f m := by
  induction n generalizing m with
  | zero => rw [sum_range_zero]; exact mul_nonneg (by positivity) (hf _)
  | succ n ih =>
    rw [sum_range_succ']
    have hh := ih (m:=m+1) fun i hi => hle i (by omega)
    simp only [Nat.add_zero,← Nat.add_assoc,show ∀ i, m+1+i+1=m+1+1+i from fun i => by omega]
    have hh' := mul_le_mul_of_nonneg_right hs (hf (m+1))
    linarith only [hh,hh',hle m le_rfl]

theorem both_tails (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (hl : ∀ i, i < m → f i ≤ r * f (i+1))
    (hu : ∀ i, m ≤ i → f (i+1) ≤ r * f i) (n : ℕ) :
    ∑ i ∈ range (m+1+n), f i ≤ (1+4*r) * f m := by
  rw [sum_range_add,sum_range_succ]
  linarith only [left_tail hf hr hs hl,right_tail hf hr hs hu n]

end Defect

end Exciton
