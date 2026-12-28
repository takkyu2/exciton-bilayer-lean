module

public import Exciton.CutGuard

/-! Summation, two-sided real-part bounds, and compression to an arbitrary particle sector. -/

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

namespace Guard

omit [Fintype I] [DecidableEq I] in
theorem zero : Guard (0:Mat I) 0 := by
  intro z _
  simp [symmPart]

omit [Fintype I] [DecidableEq I] in
theorem sum {E : Type} (T : Finset E) {V H : E → Mat I}
    (h : ∀ e ∈ T, Guard (V e) (H e)) : Guard (∑ e ∈ T, V e) (∑ e ∈ T, H e) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero
  | @insert e T he ih =>
    rw [sum_insert he,sum_insert he]
    exact (h e (mem_insert_self ..)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

omit [Fintype I] [DecidableEq I] in
theorem upper (h : Guard A B) : symmPart A ≤ B := by
  simpa only [one_smul] using h 1 (by simp)

omit [Fintype I] [DecidableEq I] in
theorem lower (h : Guard A B) : -B ≤ symmPart A := by
  have he := h (-1) (by simp)
  rw [neg_one_smul,← neg_one_smul ℝ A,symm_real,neg_one_smul] at he
  exact neg_le.mp he

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem corner (h : Guard A B) (W : Matrix I J ℂ) :
    Guard (Wᴴ*A*W) (Wᴴ*B*W) := by
  intro z hz
  have ht := (Matrix.le_iff.mp (h z hz)).conjTranspose_mul_mul_same W
  rw [Matrix.mul_sub,Matrix.sub_mul] at ht
  rw [← Matrix.smul_mul,← Matrix.mul_smul]
  have he : symmPart (Wᴴ*(z • A)*W) = Wᴴ * symmPart (z • A) * W := by
    simp only [symmPart,conjTranspose_smul,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_add,
      Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [he]
  exact Matrix.le_iff.mpr ht

end Guard


end Circuit

end Exciton
