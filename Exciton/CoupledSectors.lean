module

public import Exciton.CoupledTrace
public import Exciton.CoupledCount

/-! The exact canonical heat trace for a pair of equal spins on both sides of half filling. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

def heat (n k : ℕ) (z : ℂ) := (mask n k * exp (z • cas n)).trace
def price (m : ℕ) (z : ℂ) := Complex.exp (z * ((m:ℂ)*(m+1)))

theorem high_delta (z : ℂ) (hm : m ≤ n) :
    heat n (n+m) z - heat n (n+(m+1)) z = price m z := by
  have he : excess n (n+m) 1 = 1 := by
    change (mask n (n+m) * 1).trace - (mask n (n+m+1)*1).trace = _
    rw [Matrix.mul_one,Matrix.mul_one,Nat.add_assoc,mask_high,mask_high,
      show n+1-m = n+1-(m+1)+1 by omega]
    push_cast
    ring
  change excess n (n+m) (exp (z • cas n)) = _
  rw [excess_exp,he,mul_one,Nat.cast_add,add_sub_cancel_left]
  rfl

theorem low_delta (z : ℂ) (hm : m < n) :
    heat n (n-m) z - heat n (n-(m+1)) z = price m z := by
  have he : excess n (n-(m+1)) 1 = -1 := by
    change (mask n (n-(m+1)) * 1).trace - (mask n (n-(m+1)+1)*1).trace = _
    rw [Matrix.mul_one,Matrix.mul_one,mask_low (by omega),mask_low (by omega)]
    push_cast
    ring
  have ht := excess_exp n (n-(m+1)) z
  rw [he,Nat.cast_sub hm,Nat.cast_succ,
    show ((n:ℂ)-(m+1)-n)*((n:ℂ)-(m+1)-n+1) = (m:ℂ)*(m+1) by ring,mul_neg_one] at ht
  rw [show n-m = n-(m+1)+1 by omega,← neg_sub]
  exact neg_eq_iff_eq_neg.mpr ht

theorem flip_heat (z : ℂ) (hm : m ≤ n) :
    heat n (n-m) z = heat n (n+m) z := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hh := (low_delta z hm).trans (high_delta z (Nat.le_of_succ_le hm)).symm
    rw [ih (by omega)] at hh
    linear_combination -hh

theorem high_heat (z : ℂ) (hm : m ≤ n+1) :
    heat n (n+m) z = ∑ j ∈ Icc m n, price j z := by
  induction hm using Nat.decreasingInduction with
  | self => simp [heat,mask_empty]
  | of_succ m hm ih =>
    have he : Icc m n = insert m (Icc (m+1) n) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp),← ih]
    exact sub_eq_iff_eq_add.mp (high_delta z (by omega))

theorem low_heat (z : ℂ) (hm : m ≤ n) :
    heat n (n-m) z = ∑ j ∈ Icc m n, price j z := by
  rw [flip_heat z hm,high_heat z (by omega)]

end Coupled

end Exciton
