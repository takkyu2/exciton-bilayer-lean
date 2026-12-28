module

public import Exciton.CoupledSpeed

/-! Arbitrary real-time evolution of one harmonic costs at most a linear loss in elapsed time. -/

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

theorem rms_mix (hh : H.IsHermitian) (hp : 0 < (exp H).trace.re)
    (ha : ‖A‖ ≤ a) (hc : ‖V‖ ≤ c) (hp' : ‖P‖ ≤ b)
    (hb : rms H B ≤ r) (hd : rms H D ≤ r) :
    rms H (A*B + V*D + P) ≤ 4 * (a*r + c*r + b) := by
  have h₁ := (rms_mul hh ha B).trans
    (mul_le_mul_of_nonneg_left hb ((norm_nonneg _).trans ha))
  have h₂ := (rms_mul hh hc D).trans
    (mul_le_mul_of_nonneg_left hd ((norm_nonneg _).trans hc))
  have h₃ := (rms_norm hh hp P).trans hp'
  apply le_trans (rms_linear hh _ _)
  linarith [rms_linear hh (A*B) (V*D),rms_ge H P]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem short_time (d : Bool) (m : ℕ) :
    rms (gas n v g) (bracket (gas n v g) (arc n κ d ^ m)) ≤
      40 * 16^m * jitter n v g κ := by
  have hh := gas_adj n v g
  rw [harmonics]
  rw [rms_smul hh,abs_neg,abs_of_pos h.pos,← Matrix.smul_mul]
  have hl := rms_mix hh h.gas_positive (h.kick m d) (h.speed m d) (h.acceleration m d)
    (h.step_noise d) h.mag_noise
  apply le_trans (mul_le_mul_of_nonneg_left hl h.pos.le)
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ 16) m
  have he := mul_le_mul_of_nonneg_right ht
    (mul_nonneg h.pos.le (Real.sqrt_nonneg (2*noise n g)))
  unfold jitter
  linarith [mul_nonneg (by positivity : 0 ≤ (16:ℝ)^m) h.error_pos.le,
    mul_nonneg (by positivity : 0 ≤ (16:ℝ)^m) h.pos.le]

theorem time_bound (t : ℝ) (q : ℤ) :
    rms (gas n v g) (turn (gas n v g) (wave n κ q) t - wave n κ q) ≤
      80 * 16^q.natAbs * jitter n v g κ * |t| := by
  unfold wave
  apply (turn_diff (gas_adj ..) _ _).trans
  apply le_trans (mul_le_mul_of_nonneg_left (h.short_time _ _) (by positivity))
  exact le_of_eq (by ring)

end Zone

end Coupled

end Exciton
