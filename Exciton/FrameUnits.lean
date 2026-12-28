module

public import Exciton.ShipRules

/-! Matrix units in a rectangular orthonormal frame. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
variable {i j k l : J}

def unitAt (W : Matrix I J ℂ) (i j : J) := W * Matrix.single i j (1:ℂ) * Wᴴ

omit [Fintype I] [DecidableEq I] in
theorem unit_entry (W : Matrix I J ℂ) (i j : J) (x y : I) :
    unitAt W i j x y = W x i * conj (W y j) := by
  simp [unitAt,Matrix.mul_apply,Matrix.single_apply,ite_and,mul_ite,ite_mul]

omit [Fintype I] [DecidableEq I] in
theorem unit_adj (W : Matrix I J ℂ) (i j : J) : (unitAt W i j)ᴴ = unitAt W j i := by
  ext x y
  simp [unit_entry,mul_comm]

omit [DecidableEq I] in
theorem unit_mul (h : Wᴴ * W = 1) (i j k l : J) :
    unitAt W i j * unitAt W k l = if j = k then unitAt W i l else 0 := by
  simp only [unitAt,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ W,h,Matrix.one_mul]
  rw [← Matrix.mul_assoc (Matrix.single _ _ _)]
  split
  · next he => rw [he,Matrix.single_mul_single_same,one_mul]
  next he => rw [Matrix.single_mul_single_of_ne _ _ _ _ he,Matrix.zero_mul,Matrix.mul_zero]

omit [Fintype I] [DecidableEq I] in
theorem unit_sum (W : Matrix I J ℂ) :
    ∑ i, unitAt W i i = W * Wᴴ := by
  ext x y
  simp [Matrix.sum_apply,unit_entry,Matrix.mul_apply]

omit [Fintype I] [DecidableEq I] in
theorem unit_expansion (W : Matrix I J ℂ) (H : Mat J) :
    W * H * Wᴴ = ∑ i, ∑ j, H i j • unitAt W i j := by
  ext x y
  simp only [Matrix.mul_apply,Finset.sum_mul,conjTranspose_apply,Matrix.sum_apply,unit_entry,
    Matrix.smul_apply,smul_eq_mul,Complex.star_def]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring


end Embed

end Exciton
