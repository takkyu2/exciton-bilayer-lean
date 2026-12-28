module

public import Exciton.CoupledVariance

/-! Calculus of thermal mean-square errors, with no commutation assumption on the insertions. -/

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

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

theorem scatter_neg (H A : Mat I) : scatterSq H (-A) = scatterSq H A := by
  simp [scatterSq]

theorem scatter_mul (hh : H.IsHermitian) (ha : ‖A‖ ≤ a) (B : Mat I) :
    scatterSq H (A*B) ≤ a^2 * scatterSq H B := by
  have hp : IsSelfAdjoint (Aᴴ*A) := by
    simp [IsSelfAdjoint,star_eq_conjTranspose,conjTranspose_mul]
  have ht := IsSelfAdjoint.le_algebraMap_norm_self _ hp
  rw [Algebra.algebraMap_eq_smul_one,l2_opNorm_conjTranspose_mul_self,← sq] at ht
  have he := ht.trans (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ha 2)
    (zero_le_one : (0:Mat I) ≤ 1))
  have hm := (Matrix.le_iff.mp he).conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    ← Matrix.mul_assoc Bᴴ Aᴴ A,Matrix.mul_assoc (Bᴴ * Aᴴ),← conjTranspose_mul] at hm
  have hl := increasing hh (Matrix.le_iff.mpr hm)
  rwa [map_smul,smul_eq_mul] at hl

theorem scatter_smul (H A : Mat I) (a : ℝ) :
    scatterSq H (a • A) = a^2 * scatterSq H A := by
  rw [scatterSq,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    map_smul,smul_eq_mul,sq]
  rfl

theorem scatter_add (hh : H.IsHermitian) (A B : Mat I) :
    scatterSq H (A+B) ≤ 2 * (scatterSq H A + scatterSq H B) := by
  have ht := scatter_ge hh (A-B)
  simp only [scatterSq,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,map_add,map_sub] at ht ⊢
  linarith

theorem scatter_sub (hh : H.IsHermitian) (A B : Mat I) :
    scatterSq H (A-B) ≤ 2 * (scatterSq H A + scatterSq H B) := by
  simpa only [scatter_neg,sub_eq_add_neg] using scatter_add hh A (-B)

theorem scatter_three (hh : H.IsHermitian) (A B D : Mat I) :
    scatterSq H (A+B+D) ≤ 4 * (scatterSq H A + scatterSq H B + scatterSq H D) := by
  exact (scatter_add hh (A+B) D).trans (by linarith [scatter_add hh A B,scatter_ge hh D])

end Coupled

end Exciton
