module

public import Exciton.CoupledZone

/-! Near unitarity of the normalized transverse ladder in the thermal seminorm. -/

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

def shiftZ (n : ℕ) (v : ℝ) (d : Bool) :=
  (2:ℝ) • axis n true + (sign d + v) • (1:Mat (Pair n))

theorem shift_identity (n : ℕ) (v : ℝ) (d : Bool) :
    shiftZ n v d * shiftZ n (-v) d =
      ((n+1:ℝ)^2-v^2) • (1:Mat (Pair n)) -
      (4:ℝ) • ((ladder n true d)ᴴ * ladder n true d) := by
  have ht : height n = (((n:ℝ)*(n+2)/4:ℝ):ℂ) := by unfold height; push_cast; rfl
  rw [ladder_square,ht,Complex.coe_smul,shiftZ,shiftZ]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_one]
  cases d <;> simp only [sign,Bool.false_eq_true,ite_false,ite_true] <;> module

namespace Zone
variable (h : Zone n v g κ)
include h

theorem up_down (d : Bool) :
    arc n κ (!d) * arc n κ d - 1 =
      -((κ^2/4) • (shiftZ n v d * shiftZ n (-v) d)) := by
  rw [arc,arc,← ladder_adj,Matrix.smul_mul,Matrix.mul_smul,smul_smul,shift_identity,
    smul_sub,smul_smul,smul_smul,show κ^2 / 4 * ((n+1:ℝ)^2-v^2) = 1 by
      linarith [h.transverse]]
  module

theorem shift_norm (d : Bool) : ‖shiftZ n v d‖ ≤ 4*(n+1:ℝ) := by
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,norm_one,mul_one,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    Real.norm_eq_abs]
  have hp : |sign d| = 1 := by cases d <;> simp [sign]
  have hl := abs_add_le (sign d) v
  rw [hp,abs_of_pos h.tilt] at hl
  linarith [h.cap,axis_norm n true]

theorem shift_rms (d : Bool) :
    rms (gas n v g) (shiftZ n (-v) d) ≤ 2*(Real.sqrt (loss n v g)+1) := by
  have ha := gas_adj n v g
  rw [show shiftZ n (-v) d = dev (axis n true) v + sign d • (1:Mat (Pair n)) by
    unfold shiftZ dev; module]
  apply le_trans (rms_linear ha _ _)
  have hh := rms_norm ha h.gas_positive (sign d • (1:Mat (Pair n)))
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,show |sign d|=1 by cases d <;> simp [sign]] at hh
  exact mul_le_mul_of_nonneg_left (add_le_add (h.local_noise true) hh) (by norm_num)

theorem turn_cost (d : Bool) :
    rms (gas n v g) (arc n κ (!d) * arc n κ d - 1) ≤ 8 * err n v g κ := by
  have ha := gas_adj n v g
  rw [h.up_down,rms,scatter_neg]
  change rms _ _ ≤ _
  rw [rms_smul ha,abs_of_nonneg (by positivity : 0 ≤ κ^2/4)]
  apply le_trans (mul_le_mul_of_nonneg_left (rms_mul ha (h.shift_norm _) _) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.shift_rms _)
    (by positivity)) (by positivity))
  have h₁ := h.scale
  have h₂ := mul_le_mul_of_nonneg_right h.length
    (show 0 ≤ κ*(Real.sqrt (loss n v g)+1) by positivity)
  unfold err
  linarith [mul_nonneg h.scale.le (Real.sqrt_nonneg (2*noise n g))]

end Zone

end Coupled

end Exciton
