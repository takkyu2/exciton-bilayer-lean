module

public import Exciton.CoupledPassField

/-! Trace estimates for moving a whole time-ordered word through the heat kernel. -/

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

theorem imaginary_norm [Nonempty I] (h : H.IsHermitian) (t : ℝ) :
    ‖evol H (t*Complex.I)‖ = 1 := by
  have he := congrArg norm (evol_unit h t)
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at he
  nlinarith [norm_nonneg (evol H (t*Complex.I))]

theorem raw_cons (n : ℕ) (v g κ : ℝ) (x : Letter) (t : ℝ) (w : List Moment) :
    raw n v g κ ((x,t)::w) = x.value n κ * evol (gas n v g) (t*Complex.I) *
      raw n v g κ w := by simp [raw]

theorem raw_append (n : ℕ) (v g κ : ℝ) (w l : List Moment) :
    raw n v g κ (w++l) = raw n v g κ w * raw n v g κ l := by simp [raw]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem raw_norm (w : List Moment) : ‖raw n v g κ w‖ ≤ 4^w.length := by
  induction w with
  | nil => simp [raw]
  | cons p w ih =>
    rcases p with ⟨x,t⟩
    rw [raw_cons,List.length_cons,pow_succ']
    apply (norm_mul_le ..).trans
    apply mul_le_mul _ ih (norm_nonneg _) (by norm_num)
    exact (norm_mul_le ..).trans (by rw [imaginary_norm (gas_adj ..),mul_one]; exact h.value_norm _)

theorem raw_passes (w : List Moment) :
    Passes (gas n v g) (raw n v g κ w) (8^w.length * (4096*jitter n v g κ)) := by
  have he := h.jitter_pos
  have hp := h.gas_positive
  induction w with
  | nil =>
    rw [show raw n v g κ [] = 1 by simp [raw]]
    exact (passes_exact hp (Commute.one_right _)).mono hp (by positivity)
  | cons p w ih =>
    rcases p with ⟨x,t⟩
    rw [raw_cons,List.length_cons,pow_succ',Matrix.mul_assoc]
    have hu := (imaginary_norm (gas_adj n v g) t).le
    have hh := (passes_exact hp (A:=evol (gas n v g) (t*Complex.I))
      ((Commute.refl _).smul_right _).exp_left.exp_right).mul hp ih le_rfl
      (by positivity) hu (h.raw_norm w)
    rw [mul_zero,one_mul,zero_add] at hh
    have hk := (norm_mul_le ..).trans (mul_le_mul hu (h.raw_norm w) (norm_nonneg _) zero_le_one)
    rw [one_mul] at hk
    apply ((h.field_passes x).mul hp hh (by positivity) (by positivity) (h.value_norm x) hk).mono hp
    have hx := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (4:ℝ) ≤ 8) w.length
    linarith [mul_le_mul_of_nonneg_right hx he.le,mul_nonneg (pow_nonneg
      (by norm_num : (0:ℝ) ≤ 8) w.length) he.le]

end Zone

end Coupled

end Exciton
