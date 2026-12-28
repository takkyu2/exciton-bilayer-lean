module

public import Exciton.FanResolved

/-! A spin of width n, in the basis ordered by the number of pairs. -/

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

abbrev At (n : ℕ) := Fin (n+1)
abbrev Pair (n : ℕ) := At n × At n

def coord (i : At n) : ℝ := (i.val : ℝ) - n/2
def pace (i : At n) : ℝ := Real.sqrt (((i.val:ℝ)+1)*((n:ℝ)-i.val))
def zed (n : ℕ) : Mat (At n) := diagonal fun i => (coord i : ℂ)
def raise (n : ℕ) : Mat (At n) :=
  Matrix.of fun i j => if i.val = j.val+1 then (pace j:ℂ) else 0

theorem rise (i j : At n) : raise n i j =
    if i.val = j.val+1 then (pace j:ℂ) else 0 := rfl

theorem descend (i j : At n) : (raise n)ᴴ i j =
    if j.val = i.val+1 then (pace i:ℂ) else 0 := by
  simp [conjTranspose_apply,rise,apply_ite star]

theorem scatter (i : At n) : (pace i:ℂ)^2 = (i.val+1:ℂ)*((n:ℂ)-i.val) := by
  have hi : (i.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold pace
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by have := sub_nonneg.mpr hi; positivity)]
  push_cast; rfl

theorem zed_adj (n : ℕ) : (zed n).IsHermitian := by
  ext i j
  by_cases h : i = j <;> simp [zed,h,Ne.symm]

theorem next_value (i j : At n) (h : i.val = j.val+1) :
    (coord i:ℂ) = (coord j:ℂ)+1 := by
  unfold coord
  rw [h]
  push_cast
  ring

theorem rise_grade (n : ℕ) :
    zed n * raise n = raise n * zed n + raise n := by
  ext i j
  simp only [zed,diagonal_mul,mul_diagonal,Matrix.add_apply,rise]
  split
  · next h => rw [next_value _ _ h]; ring
  ring

end Coupled

end Exciton
