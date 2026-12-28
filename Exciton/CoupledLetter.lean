module

public import Exciton.CoupledAdd

/-! Action of each normalized spin component on a phase harmonic. -/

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

inductive Letter
  | hop (i d : Bool)
  | pole (i : Bool)
  deriving DecidableEq, Fintype

namespace Letter

def value (n : ℕ) (κ : ℝ) : Letter → Mat (Pair n)
  | hop i d => κ • ladder n i d
  | pole i => κ • axis n i

def charge : Letter → ℤ
  | hop _ d => shift d
  | pole _ => 0

def signal (v κ : ℝ) : Letter → ℝ
  | hop _ _ => 1
  | pole _ => κ*v/2

theorem abs_charge (x : Letter) : x.charge.natAbs ≤ 1 := by
  cases x with
  | hop i d => cases d <;> simp [charge,shift]
  | pole i => simp [charge]

end Letter

namespace Zone
variable (h : Zone n v g κ)
include h

theorem value_norm (x : Letter) : ‖x.value n κ‖ ≤ 4 := by
  cases x
  · exact h.bound (ladder_norm ..)
  exact h.bound (axis_norm ..)

theorem signal_norm (x : Letter) : |x.signal v κ| ≤ 2 := by
  cases x
  · simp [Letter.signal]
  exact h.target_bound

theorem move_letter (x : Letter) (q : ℤ) :
    rms (gas n v g) (x.value n κ * wave n κ q - wave n κ q * x.value n κ) ≤
      8^q.natAbs * (8 * err n v g κ) := by
  apply (rms_norm (gas_adj ..) h.gas_positive _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h.small (by norm_num : (0:ℝ) ≤ 8))
    (show 0 ≤ (8:ℝ)^q.natAbs by positivity))
  cases x with
  | hop i d => exact h.commute (toward_ladder n i d) q
  | pole i => exact h.commute (toward_axis n i) q

theorem effect (x : Letter) (q : ℤ) :
    rms (gas n v g) (wave n κ q * x.value n κ - x.signal v κ • wave n κ (q+x.charge)) ≤
      8^q.natAbs * (18 * err n v g κ) := by
  have ha := gas_adj n v g
  have hp := h.error_pos
  have hw : ‖wave n κ q‖ ≤ 8^q.natAbs :=
    (h.wave_norm q).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  cases x with
  | hop i d =>
    simp only [Letter.value,Letter.signal,one_smul,Letter.charge]
    apply le_trans (rms_triangle ha _ (wave n κ q * arc n κ d) _)
    rw [← Matrix.mul_sub]
    have he := (rms_mul ha hw (κ • ladder n i d - arc n κ d)).trans
      (mul_le_mul_of_nonneg_left (h.compare_side i d) (by positivity))
    linarith [h.add_arc q d]
  | pole i =>
    simp only [Letter.value,Letter.signal,Letter.charge,add_zero]
    have he := (rms_mul ha hw _).trans (mul_le_mul_of_nonneg_left (h.compare_axis i)
      (by positivity))
    rw [Matrix.mul_sub,show wave n κ q * ((κ*v/2) • (1:Mat (Pair n))) =
        (κ*v/2) • wave n κ q by rw [Matrix.mul_smul,Matrix.mul_one]] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem step (x : Letter) (q : ℤ) :
    rms (gas n v g) (x.value n κ * wave n κ q - x.signal v κ • wave n κ (q+x.charge)) ≤
      8^q.natAbs * (52 * err n v g κ) := by
  apply le_trans (rms_triangle (gas_adj ..) _ (wave n κ q * x.value n κ) _)
  linarith [h.move_letter x q,h.effect x q]

end Zone

end Coupled

end Exciton
