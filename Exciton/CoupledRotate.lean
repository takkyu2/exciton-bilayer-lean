module

public import Exciton.CoupledClock

/-! Thermal seminorm bounds under real-time evolution using only a first commutator. -/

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

theorem phase_norm (t a b : ℝ) : ‖Complex.exp (t*Complex.I*((a:ℂ)-b))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

theorem phase_sub (t a b : ℝ) :
    ‖Complex.exp (t*Complex.I*((a:ℂ)-b)) - 1‖ ≤ 2*|t| * ‖(a:ℂ)-b‖ := by
  let z := t*Complex.I*((a:ℂ)-b)
  have he : 2*|t| * ‖(a:ℂ)-b‖ = 2*‖z‖ := by
    rw [show z = t*Complex.I*((a:ℂ)-b) from rfl,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  rw [he]
  rcases le_total ‖z‖ 1 with h|h
  · exact Complex.norm_exp_sub_one_le h
  exact (norm_sub_le ..).trans (by rw [phase_norm,norm_one]; linarith)

theorem spectral_sq (h : H.IsHermitian) (A : Mat I) :
    massOf (Aᴴ * A) H = ∑ i, ∑ j, Real.exp (h.eigenvalues i) * ‖Cold.rotate h A j i‖^2 := by
  rw [mass_cross h]
  have he (w : ℂ) : (conj w * w).re = ‖w‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  simp only [he]

theorem spectral_le (h : H.IsHermitian) (ha : 0 ≤ a)
    (he : ∀ j i, ‖Cold.rotate h A j i‖ ≤ a * ‖Cold.rotate h B j i‖) :
    rms H A ≤ a * rms H B := by
  apply rms_mono h (mul_nonneg ha (rms_ge _ _))
  rw [mul_pow,rms_sq h,scatterSq,scatterSq,average_eq,average_eq,← mul_div_assoc]
  have hp : 0 ≤ (exp H).trace.re := by simpa [massOf] using mass_ge unit h
  apply div_le_div_of_nonneg_right _ hp
  change massOf _ _ ≤ _ * massOf _ _
  rw [spectral_sq h,spectral_sq h]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (he j i) 2)
    (Real.exp_pos _).le).trans
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem turn_le (h : H.IsHermitian) (A : Mat I) (t : ℝ) :
    rms H (turn H A t) ≤ rms H A := by
  apply le_trans _ (one_mul (rms H A)).le
  apply spectral_le h zero_le_one
  intro j i
  rw [turn_entry,norm_mul,phase_norm]

theorem turn_diff (h : H.IsHermitian) (A : Mat I) (t : ℝ) :
    rms H (turn H A t - A) ≤ 2*|t| * rms H (bracket H A) := by
  apply spectral_le h (by positivity)
  intro j i
  have hs : Cold.rotate h (turn H A t - A) = Cold.rotate h (turn H A t) - Cold.rotate h A :=
    by rw [Cold.rotate,Matrix.mul_sub,Matrix.sub_mul]; rfl
  rw [hs,Matrix.sub_apply,turn_entry,← sub_one_mul,Fermi.bracket_def,rotate_commutator,
    norm_mul,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (phase_sub ..) (norm_nonneg _)

end Coupled

end Exciton
