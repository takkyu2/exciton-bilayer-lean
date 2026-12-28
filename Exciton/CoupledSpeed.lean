module

public import Exciton.CoupledDrive
public import Exciton.CoupledRotate

/-! Uniform bounds on the coefficients in the generator of time evolution of each harmonic. -/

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

theorem level_size (m : ℕ) : (m:ℝ) ≤ 2^m := by
  suffices (m:ℝ)+1 ≤ 2^m from by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    linarith [show (0:ℝ) ≤ m by positivity]

theorem level_size₂ (m : ℕ) (d : Bool) :
    |((m:ℝ)*sign d)^2+sign d*(m*sign d)| ≤ 2*4^m := by
  have h := level_size m
  have h' := pow_le_pow_left₀ (by positivity) h 2
  rw [← pow_mul,mul_comm m,pow_mul,show (2:ℝ)^2=4 by norm_num] at h'
  have hh := h.trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 4) m)
  have hm : (0:ℝ) ≤ m := by positivity
  cases d <;> simp only [sign,Bool.false_eq_true,ite_true,ite_false] <;>
    rw [abs_of_nonneg (by nlinarith)] <;> nlinarith

def jitter (n : ℕ) (v g κ : ℝ) :=
  err n v g κ + g*(1 + Real.sqrt (2*noise n g))

namespace Zone
variable (h : Zone n v g κ)
include h

theorem err_le : err n v g κ ≤ jitter n v g κ :=
  le_add_of_nonneg_right (mul_nonneg h.pos.le (by positivity))

theorem jitter_pos : 0 < jitter n v g κ := h.error_pos.trans_le h.err_le

theorem kick (m : ℕ) (d : Bool) :
    ‖bracket (plus n d)ᴴ (arc n κ d ^ m)‖ ≤ 8^m * 8 := by
  apply power_comm (h.arc_bound _)
  rw [arc,bracket_real,plus_bracket,norm_smul,norm_smul,norm_mul,norm_neg,
    Real.norm_of_nonneg h.scale.le,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show ‖sign d‖ = 1 by cases d <;> simp [sign]]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (axis_norm _ _) (by norm_num))
    h.scale.le).trans (by linarith [h.length])

theorem speed (m : ℕ) (d : Bool) :
    ‖(2*((m:ℝ)*sign d)) • (arc n κ d ^ m)‖ ≤ 8^m * 2 := by
  rw [norm_smul,norm_mul,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    show ‖sign d‖=1 by cases d <;> simp [sign],mul_one,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ m)]
  have he := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h.arc_bound d) m)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (level_size m) (by norm_num)) he
    (norm_nonneg _) (by positivity)).trans (by rw [mul_assoc,← mul_pow]; norm_num; linarith)

theorem acceleration (m : ℕ) (d : Bool) :
    ‖(((m:ℝ)*sign d)^2+sign d*(m*sign d)) • arc n κ d ^ m‖ ≤ 16^m * 2 := by
  rw [norm_smul,Real.norm_eq_abs]
  have he := (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h.arc_bound d) m)
  exact (mul_le_mul (level_size₂ m d) he (norm_nonneg _) (by positivity)).trans (by
    rw [mul_assoc,← mul_pow,show (4:ℝ)*4=16 by norm_num,mul_comm])

end Zone

end Coupled

end Exciton
