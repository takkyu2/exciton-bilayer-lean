module

public import Exciton.CoupledFlight
public import Exciton.CoupledTime

/-! One step of a time-ordered product acting on its limiting phase harmonic. -/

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

namespace Zone
variable (h : Zone n v g κ)
include h

theorem target_time (w : List Moment) (t : ℝ) :
    rms (gas n v g) (turn (gas n v g) (target n v κ w) t - target n v κ w) ≤
      80 * 32^w.length * jitter n v g κ * |t| := by
  rw [target,turn_smul,← smul_sub,rms_smul (gas_adj ..)]
  have hp := h.jitter_pos
  apply le_trans (mul_le_mul (h.amp_norm _) (h.time_bound _ _) (rms_ge ..) (by positivity))
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 16) (order_abs w)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) hp.le)
    (abs_nonneg _)) (by positivity))
  rw [show (32:ℝ) = 2*16 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem target_step (p : Moment) (w : List Moment) :
    rms (gas n v g) (p.1.value n κ * target n v κ w - target n v κ (p::w)) ≤
      52 * 32^w.length * jitter n v g κ := by
  rw [target,target,amp_cons,order_cons,Matrix.mul_smul,mul_comm (p.1.signal ..),
    ← smul_smul,← smul_sub,rms_smul (gas_adj ..)]
  apply le_trans (mul_le_mul (h.amp_norm _) (h.step _ _) (rms_ge ..) (by positivity))
  have hl := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (order_abs w)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (8:ℝ) ≤ 16) _)
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hl
    (mul_le_mul_of_nonneg_left h.err_le (by norm_num))
    (mul_nonneg (by norm_num) h.error_pos.le) (by positivity)) (by positivity))
  rw [show (32:ℝ) = 2*16 by norm_num,mul_pow]
  exact le_of_eq (by ring)

end Zone

end Coupled

end Exciton
