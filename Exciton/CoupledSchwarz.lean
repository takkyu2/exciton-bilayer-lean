module

public import Exciton.CoupledRms

/-! Taking a normalized matrix trace is bounded by the thermal root-mean-square seminorm. -/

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

variable {κ ε : ℝ}
open Fermi

theorem trace_conj (h : H.IsHermitian) (A : Mat I) :
    (exp H * Aᴴ).trace = conj (exp H * A).trace := by
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,
    (exp_positive h).isHermitian.eq,trace_mul_comm]

theorem thermal_schwarz (h : H.IsHermitian) (hp : 0 < (exp H).trace.re) (A : Mat I) :
    ‖(exp H * A).trace‖^2 ≤ (exp H).trace.re * (exp H * (Aᴴ * A)).trace.re := by
  let r := (exp H).trace.re
  let w := (exp H*A).trace
  have he := (Magnet.positive_trace (exp_positive h).posSemidef
    (posSemidef_conjTranspose_mul_self (r • A - w • (1:Mat I)))).1
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_smul,
    conjTranspose_one] at he
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,trace_sub,trace_smul,trace_conj h,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,Complex.star_def] at he
  have ht : (exp H).trace = (r:ℂ) := by
    have hh := (exp_positive h).isHermitian.eq
    have hi := congrArg Matrix.trace hh
    rw [trace_conjTranspose,Complex.star_def] at hi
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp hi)
  change ‖w‖^2 ≤ r * _
  apply le_of_mul_le_mul_left _ (show 0 < r from hp)
  simp only [Complex.zero_re,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.smul_im,
    smul_eq_mul] at he
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  have hi : (exp H).trace.im = 0 := by rw [ht,Complex.ofReal_im]
  rw [hi] at he
  dsimp only [w,r] at he ⊢
  linarith

theorem rms_trace (h : H.IsHermitian) (hp : 0 < (exp H).trace.re) (A : Mat I) :
    ‖(exp H * A).trace‖ ≤ (exp H).trace.re * rms H A := by
  apply le_of_sq_le_sq _ (mul_nonneg hp.le (rms_ge _ _))
  rw [mul_pow,rms_sq h,scatterSq,average_eq]
  convert thermal_schwarz h hp A using 1
  field_simp

end Coupled

end Exciton
