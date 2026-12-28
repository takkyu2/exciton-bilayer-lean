module

public import Exciton.CoupledArc
public import Exciton.CoupledBracket

/-! Positive and negative Fourier harmonics, with operator and commutator bounds. -/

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

def shift (d : Bool) : ℤ := if d then 1 else -1

def wave (n : ℕ) (κ : ℝ) (q : ℤ) : Mat (Pair n) :=
  (arc n κ (decide (0 ≤ q))) ^ q.natAbs

theorem wave_zero (n : ℕ) (κ : ℝ) : wave n κ 0 = 1 := by simp [wave]

theorem wave_pos (n : ℕ) (κ : ℝ) (m : ℕ) : wave n κ (m:ℤ) = arc n κ true ^ m := by
  simp [wave]

theorem wave_neg (n : ℕ) (κ : ℝ) (m : ℕ) : wave n κ (-(m:ℤ)) = arc n κ false ^ m := by
  by_cases h : m=0
  · simp [h,wave]
  rw [wave,decide_eq_false (by omega),Int.natAbs_neg,Int.natAbs_natCast]

theorem arc_adj (n : ℕ) (κ : ℝ) (d : Bool) : (arc n κ d)ᴴ = arc n κ (!d) := by
  rw [arc,conjTranspose_smul,star_trivial,ladder_adj,arc]

theorem wave_adj (n : ℕ) (κ : ℝ) (q : ℤ) : (wave n κ q)ᴴ = wave n κ (-q) := by
  rcases le_total 0 q with h|h
  · rw [show q = (q.natAbs:ℤ) by omega,wave_pos,wave_neg,conjTranspose_pow,arc_adj]
    rfl
  rw [show q = -(q.natAbs:ℤ) by omega,neg_neg,wave_neg,wave_pos,conjTranspose_pow,arc_adj]
  rfl

theorem power_comm [Nonempty I] (ha : ‖A‖ ≤ 4) (hb : ‖bracket B A‖ ≤ b) (k : ℕ) :
    ‖bracket B (A^k)‖ ≤ 8^k*b := by
  have hp := (norm_nonneg _).trans hb
  induction k with
  | zero => simpa [bracket_def] using hp
  | succ k ih =>
    rw [pow_succ,bracket_mul,pow_succ (8:ℝ)]
    apply (norm_add_le ..).trans
    apply le_trans (add_le_add ((norm_mul_le ..).trans (mul_le_mul ih ha (norm_nonneg _)
      (by positivity))) ((norm_mul_le ..).trans (mul_le_mul
      ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (ha.trans (by norm_num : (4:ℝ) ≤ 8)) _))
      hb (norm_nonneg _) (by positivity))))
    linarith [show 0 ≤ (8:ℝ)^k*b by positivity]

namespace Zone
variable (h : Zone n v g κ)
include h

theorem wave_norm (q : ℤ) : ‖wave n κ q‖ ≤ 4^q.natAbs :=
  (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (h.arc_bound _) _)

theorem commute {A : Mat (Pair n)} (ha : ∀ d,
    ‖bracket A (ladder n true d)‖ ≤ 2*(n+1:ℝ)) (q : ℤ) :
    ‖bracket (κ • A) (wave n κ q)‖ ≤ 8^q.natAbs * (8*κ) := by
  apply power_comm (h.arc_bound _)
  rw [arc,show ∀ (a : ℝ) (A B : Mat (Pair n)), bracket (a • A) (a • B) =
      a • (a • bracket A B) from by intros; simp only [bracket_def,Matrix.smul_mul,
        Matrix.mul_smul,smul_sub],norm_smul,norm_smul,Real.norm_of_nonneg h.scale.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ha _) h.scale.le)
    h.scale.le).trans (by nlinarith [mul_le_mul_of_nonneg_left h.length h.scale.le])

end Zone

end Coupled

end Exciton
