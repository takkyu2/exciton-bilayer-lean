module

public import Exciton.CutPenalty

/-! A soft penalty for the original electron count. Removing one component changes it by a bounded scalar. -/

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

def levels (f : I → ℝ) : Mat I := diagonal fun i => (f i:ℂ)

def tax (f : I → ℝ) (m : ℕ) (r : ℝ) := levels fun i => -(r * |f i - m|)

omit [Fintype I] in
theorem levels_adj (f : I → ℝ) : (levels f).IsHermitian := by
  ext i j
  by_cases he : i = j <;> simp [levels,he,Ne.symm]

omit [Fintype I] in
theorem levels_sub (f g : I → ℝ) : levels (f-g) = levels f - levels g := by
  simp [levels,diagonal_sub]

theorem tax_comm {f : I → ℝ} (hc : Commute A (levels f)) (m : ℕ) (r : ℝ) :
    Commute A (tax f m r) := by
  show _ * _ = _ * _
  ext i j
  have ht := congrArg (fun M => M i j) hc.eq
  rw [levels,mul_diagonal,diagonal_mul,mul_comm] at ht
  rw [tax,levels,mul_diagonal,diagonal_mul,mul_comm]
  by_cases he : A i j = 0
  · simp [he]
  rw [Complex.ofReal_injective (mul_right_cancel₀ he ht)]

omit [Fintype I] in
theorem tax_le {f g : I → ℝ} (m : ℕ) (hr : 0 ≤ x) (h : ∀ i, |f i - g i| ≤ y) :
    tax f m x ≤ tax g m x + (x*y) • (1:Mat I) := by
  rw [Matrix.le_iff,tax,tax,levels,levels,← Complex.coe_smul,smul_one_eq_diagonal,
    diagonal_add,diagonal_sub]
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  have ht : |g i - m| - |f i - m| ≤ y := (abs_sub_abs_le_abs_sub (g i - m) (f i - m)).trans
    (by rw [sub_sub_sub_cancel_right,abs_sub_comm]; exact h i)
  simp only [← Complex.ofReal_add,← Complex.ofReal_sub]
  norm_cast
  linarith [mul_le_mul_of_nonneg_left ht hr]


end Defect

end Exciton
