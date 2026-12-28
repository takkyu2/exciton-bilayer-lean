module

public import Exciton.CoupledSplit
public import Exciton.CoupledLaw

/-! Thermal root-mean-square seminorm, product estimates and the trace functional. -/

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

open Fermi

def rms (H A : Mat I) := Real.sqrt (scatterSq H A)
theorem rms_ge (H A : Mat I) : 0 ≤ rms H A := Real.sqrt_nonneg _
theorem rms_sq (hh : H.IsHermitian) (A : Mat I) : rms H A ^ 2 = scatterSq H A :=
  Real.sq_sqrt (scatter_ge hh _)

theorem rms_mono (hh : H.IsHermitian) (ha : 0 ≤ a) (hc : scatterSq H A ≤ a^2) :
    rms H A ≤ a := by
  apply le_of_sq_le_sq _ ha
  rwa [rms_sq hh]

theorem rms_mul (hh : H.IsHermitian) (ha : ‖A‖ ≤ a) (B : Mat I) :
    rms H (A*B) ≤ a * rms H B := by
  apply rms_mono hh (mul_nonneg ((norm_nonneg _).trans ha) (rms_ge _ _))
  rw [mul_pow,rms_sq hh]
  exact scatter_mul hh ha _

theorem rms_linear (hh : H.IsHermitian) (A B : Mat I) :
    rms H (A+B) ≤ 2*(rms H A+rms H B) := by
  apply rms_mono hh (mul_nonneg (by norm_num) (add_nonneg (rms_ge _ _) (rms_ge _ _)))
  apply le_trans (scatter_add hh _ _)
  rw [← rms_sq hh,← rms_sq hh]
  nlinarith [rms_ge H A,rms_ge H B]

theorem rms_smul (_hh : H.IsHermitian) (a : ℝ) (A : Mat I) :
    rms H (a • A) = |a| * rms H A := by
  rw [rms,scatter_smul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem rms_norm (hh : H.IsHermitian) (hp : 0 < (exp H).trace.re) (A : Mat I) :
    rms H A ≤ ‖A‖ := by
  have he : rms H 1 = 1 := by
    simp [rms,scatterSq,normal hp]
  simpa only [mul_one,he] using rms_mul hh (le_refl ‖A‖) 1

theorem rms_reverse (H A B : Mat I) : rms H (A-B) = rms H (B-A) := by
  rw [← neg_sub B A,rms,scatter_neg]
  rfl

theorem rms_triangle (hh : H.IsHermitian) (A B D : Mat I) :
    rms H (A-D) ≤ 2*(rms H (A-B) + rms H (B-D)) := by
  simpa only [sub_add_sub_cancel] using rms_linear hh (A-B) (B-D)

end Coupled

end Exciton
