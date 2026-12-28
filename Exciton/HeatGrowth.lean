module

public import Exciton.HeatSquare

/-! Only the self-adjoint part is needed to bound the operator norm of a complex exponential. -/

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

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

def Growth (A : Mat I) (a : ℝ) := symmPart A ≤ a • (1:Mat I)

theorem symm_norm (A : Mat I) : ‖symmPart A‖ ≤ ‖A‖ := by
  unfold symmPart
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,l2_opNorm_conjTranspose,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith

theorem symm_le (A : Mat I) : symmPart A ≤ ‖A‖ • (1:Mat I) := by
  have he : IsSelfAdjoint (symmPart A) := by
    rw [IsSelfAdjoint,star_eq_conjTranspose]
    simp [symmPart,add_comm]
  have ht := IsSelfAdjoint.le_algebraMap_norm_self (symmPart A) he
  rw [Algebra.algebraMap_eq_smul_one] at ht
  exact ht.trans (smul_le_smul_of_nonneg_right (symm_norm _) zero_le_one)

theorem Growth.norm (h : ‖A‖ ≤ a) : Growth A a :=
  (symm_le A).trans (smul_le_smul_of_nonneg_right h zero_le_one)

omit [Fintype I] [DecidableEq I] in
theorem symm_add (A B : Mat I) : symmPart (A+B) = symmPart A + symmPart B := by
  simp only [symmPart,conjTranspose_add,smul_add]; abel

omit [Fintype I] [DecidableEq I] in
theorem symm_real (a : ℝ) (A : Mat I) : symmPart (a • A) = a • symmPart A := by
  simp only [symmPart,conjTranspose_smul,star_trivial,smul_add,smul_smul,mul_comm a]

omit [Fintype I] in
theorem Growth.add (ha : Growth A a) (hb : Growth B b) : Growth (A+B) (a+b) := by
  rw [Growth,symm_add,add_smul]
  exact add_le_add ha hb

theorem Growth.scale (ha : Growth A a) (ht : 0 ≤ t) : Growth (t • A) (t*a) := by
  rw [Growth,symm_real,← smul_smul]
  exact smul_le_smul_of_nonneg_left ha ht

theorem Growth.exp_le [Nonempty I] (ha : Growth A a) : ‖exp A‖ ≤ Real.exp a := by
  have hz : (A - a • (1:Mat I))ᴴ + (A - a • (1:Mat I)) ≤ 0 := by
    have he : (A - a • (1:Mat I))ᴴ + (A - a • (1:Mat I)) =
        (2:ℝ) • (symmPart A - a • (1:Mat I)) := by
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_one,symmPart]
      module
    rw [he]
    exact smul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ha)
  have hs : Commute (A - a • (1:Mat I)) (a • (1:Mat I)) :=
    (Commute.one_right _).smul_right _
  calc
    _ = ‖exp (A - a • (1:Mat I)) * exp (a • (1:Mat I))‖ := by
      rw [← Matrix.exp_add_of_commute _ _ hs,sub_add_cancel]
    _ ≤ _ := by
      rw [exp_real_one,Matrix.mul_smul,Matrix.mul_one,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (exp_contracts hz)


end Virtual

end Exciton
