module

public import Exciton.CoupledMarked

/-! Two opposite harmonics nearly cancel in thermal root mean square, including above the spin cutoff. -/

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

def echo (q : ℤ) : List Moment := List.replicate q.natAbs (.hop true (decide (0 ≤ q)),0)

theorem echo_raw (n : ℕ) (v g κ : ℝ) (q : ℤ) :
    raw n v g κ (echo q) = wave n κ q := by
  simp [raw,echo,wave,Letter.value,arc]

theorem echo_order (q : ℤ) : order (echo q) = q := by
  by_cases h : 0 ≤ q
  · simp [order,echo,Letter.charge,shift,h]
  simp [order,echo,Letter.charge,shift,h,abs_of_neg (lt_of_not_ge h)]

theorem echo_target (n : ℕ) (v κ : ℝ) (q : ℤ) :
    target n v κ (echo (-q) ++ echo q) = 1 := by
  have he : order (echo (-q) ++ echo q) = 0 := by
    rw [show order (echo (-q) ++ echo q) = order (echo (-q)) + order (echo q) by simp [order],
      echo_order,echo_order,neg_add_cancel]
  rw [target,he,wave_zero]
  simp [amp,echo,Letter.signal]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem unison (q : ℤ) :
    rms (gas n v g) (wave n κ (-q) * wave n κ q - 1) ≤
      200 * 1024^q.natAbs * jitter n v g κ := by
  have he := h.flight_cost (echo (-q) ++ echo q)
  have hs : signed (echo (-q) ++ echo q) = 0 := by simp [signed,echo]
  rw [← closed_time _ hs,raw_append,echo_raw,echo_raw,echo_target,
    List.length_append,show (echo (-q)).length + (echo q).length = 2*q.natAbs by
      simp [echo,two_mul],pow_mul,show (32:ℝ)^2 = 1024 by norm_num,
    show duration (echo (-q) ++ echo q) = 0 by simp [duration,echo],add_zero,mul_one] at he
  exact he

end Zone

end Coupled

end Exciton
