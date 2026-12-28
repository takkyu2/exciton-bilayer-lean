module

public import Exciton.PulseWait
public import Exciton.CoupledNotes
public import Exciton.JoinedNet

/-! Summing the three exchange notes gives a single cosine with twice the boundary phase. -/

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


theorem note_cosine (a l : Bool) (γ φ v κ : ℝ) (x y : ℂ) :
    (∑ k : Note, tone γ (Virtual.phase φ) k *
      (markValue v κ x (firstLetter a k) * markValue v κ y (lastLetter l k))) =
    (γ:ℂ) * (Complex.cos (x-y+2*φ) - ((κ*v/2:ℝ):ℂ)^2) := by
  have hp : (Virtual.phase φ)^2 * (Complex.exp (x*Complex.I) * Complex.exp (-y*Complex.I)) =
      Complex.exp ((x-y+2*φ)*Complex.I) := by
    rw [Virtual.phase,sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  have hm : ((Virtual.phase φ)⁻¹)^2 * (Complex.exp (-x*Complex.I) * Complex.exp (y*Complex.I)) =
      Complex.exp (-(x-y+2*φ)*Complex.I) := by
    rw [Virtual.phase,← Complex.exp_neg,sq,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
    congr 1
    ring
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [tone,markValue,firstLetter,lastLetter,Letter.charge,Letter.signal,shift,phase,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,Int.cast_zero,Int.cast_one,
    Int.cast_neg,zero_mul,Complex.exp_zero,one_mul,neg_one_mul,Complex.ofReal_one,mul_one]
  rw [mul_assoc (_ / 2) _ (_ * _),hp,mul_assoc (_ / 2) _ (_ * _),hm,Complex.cos]
  simp only [neg_mul]
  ring

theorem name_estimate (h : Zone n v g κ) (hz : |z.im| ≤ 1) (x : Option Letter) :
    ‖nameOf v κ z x‖ ≤ 6144 ^ effort x := by
  cases x with
  | none => simp [nameOf,effort]
  | some x =>
    rw [nameOf,markValue,norm_mul,Complex.norm_real,Real.norm_eq_abs,effort,pow_one]
    have hp : (3:ℝ)^x.charge.natAbs ≤ 3^1 := pow_le_pow_right₀ (by norm_num) x.abs_charge
    refine (mul_le_mul ((phase_le x.charge hz).trans hp) (h.signal_norm x) (by positivity)
      (by norm_num)).trans ?_
    norm_num

end Coupled

end Exciton
