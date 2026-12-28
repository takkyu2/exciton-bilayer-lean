module

public import Exciton.CutScreen

/-! Quadratic form estimates for all real parts of a complex operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
open scoped MatrixOrder

def Guard (A C : Mat I) := ∀ z : ℂ, ‖z‖ ≤ 1 → symmPart (z • A) ≤ C

namespace Guard

omit [DecidableEq I] [Fintype I] in
theorem add (h : Guard A C) (k : Guard B D) : Guard (A+B) (C+D) := by
  intro z hz
  rw [smul_add,symm_add]
  exact add_le_add (h z hz) (k z hz)

omit [DecidableEq I] [Fintype I] in
theorem expand (h : Guard A C) (ht : C ≤ D) : Guard A D := fun z hz => (h z hz).trans ht

theorem norm (ha : ‖A‖ ≤ a) : Guard A (a • (1:Mat I)) := by
  intro z hz
  exact Growth.norm (show ‖z • A‖ ≤ a by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ha)

theorem scale (h : Guard A C) (t : ℝ) : Guard (t • A) (|t| • C) := by
  intro z hz
  rw [smul_comm,symm_real]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]; exact smul_le_smul_of_nonneg_left (h z hz) ht
  rw [abs_of_nonpos ht]
  have he := smul_le_smul_of_nonneg_left (h (-z) (by rwa [norm_neg])) (neg_nonneg.mpr ht)
  rw [neg_smul z,show symmPart (-(z • A)) = -symmPart (z • A) by
    rw [← neg_one_smul ℝ (z • A),symm_real,neg_one_smul],neg_smul,smul_neg,neg_neg] at he
  exact he

omit [DecidableEq I] in
theorem sandwich (h : Guard A C) (hp : P.IsHermitian) : Guard (P*A*P) (P*C*P) := by
  intro z hz
  have ht := (Matrix.le_iff.mp (h z hz)).conjTranspose_mul_mul_same P
  rw [hp.eq,Matrix.mul_sub,Matrix.sub_mul] at ht
  rw [← Matrix.smul_mul,← Matrix.mul_smul,symm_sandwich hp]
  exact Matrix.le_iff.mpr ht

end Guard


end Circuit

end Exciton
