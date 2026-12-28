module

public import Exciton.CoupledPower

/-! Moving the angular harmonic by one step, including cancellation of opposite directions. -/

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

theorem cancel (m : ℕ) (d : Bool) :
    rms (gas n v g) (arc n κ (!d) ^ (m+1) * arc n κ d - arc n κ (!d)^m) ≤
      4^m * (8 * err n v g κ) := by
  rw [pow_succ,Matrix.mul_assoc]
  have hz : ∀ A B : Mat (Pair n), A * B - A = A * (B-1) := by
    intro A B
    rw [Matrix.mul_sub,Matrix.mul_one]
  rw [hz]
  exact (rms_mul (gas_adj ..) ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h.arc_bound _) m)) _).trans
    (mul_le_mul_of_nonneg_left (h.turn_cost _) (by positivity))

theorem add_arc (q : ℤ) (d : Bool) :
    rms (gas n v g) (wave n κ q * arc n κ d - wave n κ (q + shift d)) ≤
      8^q.natAbs * (8 * err n v g κ) := by
  have hp := h.error_pos
  have hz : rms (gas n v g) 0 = 0 := by simp [rms,scatterSq]
  have hr (m : ℕ) (hm : m ≤ q.natAbs) : (4:ℝ)^m ≤ 8^q.natAbs :=
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (4:ℝ) ≤ 8) m).trans
      (pow_le_pow_right₀ (by norm_num) hm)
  cases d
  · by_cases he : q ≤ 0
    · rw [show q + shift false = -((q.natAbs+1:ℕ):ℤ) by simp only [shift,Bool.false_eq_true,ite_false]; omega,
        show wave n κ q = arc n κ false ^ q.natAbs by
          exact (congrArg (wave n κ) (show q = -(q.natAbs:ℤ) by omega)).trans (wave_neg ..),
        wave_neg,pow_succ,sub_self,hz]
      positivity
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, q = ((m+1:ℕ):ℤ) := ⟨q.natAbs-1,by omega⟩
    rw [show ((m+1:ℕ):ℤ)+shift false = (m:ℤ) by simp [shift],wave_pos,wave_pos]
    exact (h.cancel m false).trans (mul_le_mul_of_nonneg_right (hr m (by omega)) (by positivity))
  by_cases he : 0 ≤ q
  · rw [show q + shift true = ((q.natAbs+1:ℕ):ℤ) by simp only [shift,ite_true]; omega,
      show wave n κ q = arc n κ true ^ q.natAbs by
        exact (congrArg (wave n κ) (show q = (q.natAbs:ℤ) by omega)).trans (wave_pos ..),
      wave_pos,pow_succ,sub_self,hz]
    positivity
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, q = -((m+1:ℕ):ℤ) := ⟨q.natAbs-1,by omega⟩
  rw [show -((m+1:ℕ):ℤ)+shift true = -(m:ℤ) by simp [shift],wave_neg,wave_neg]
  exact (h.cancel m true).trans (mul_le_mul_of_nonneg_right (hr m (by omega)) (by positivity))

end Zone

end Coupled

end Exciton
