module

public import Exciton.CoupledMarked

/-! Weights for the adjoint action of the conserved total magnetization. -/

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

variable {p q : ℤ} {K L : Mat (Pair n)}

def Degree (A : Mat (Pair n)) (q : ℤ) := bracket (mag n) A = (q:ℝ) • A

theorem Degree.zero (h : Commute (mag n) K) : Degree K 0 := by
  rw [Degree,bracket_def,h.eq,sub_self,Int.cast_zero,zero_smul]

theorem Degree.mul (h : Degree K p) (k : Degree L q) : Degree (K*L) (p+q) := by
  unfold Degree at *
  rw [bracket_mul,h,k,Matrix.smul_mul,Matrix.mul_smul,Int.cast_add,add_smul]

theorem Degree.unchanged (h : Degree K p) (k : Commute (mag n) L) : Degree (K*L) p := by
  simpa using h.mul (Degree.zero k)

theorem Degree.off (h : Degree K p) (hp : p ≠ 0) : K.trace = 0 := by
  have he := congrArg Matrix.trace h
  rw [bracket_def,trace_sub,trace_mul_comm,sub_self,trace_smul] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hp)

theorem wave_degree (n : ℕ) (κ : ℝ) (q : ℤ) : Degree (wave n κ q) q := by
  rw [Degree,wave,power_charge]
  congr 1
  by_cases h : 0 ≤ q
  · simp [sign,h,abs_of_nonneg (show (0:ℝ) ≤ q by exact_mod_cast h)]
  simp [sign,h,abs_of_neg (show (q:ℝ) < 0 by exact_mod_cast (lt_of_not_ge h))]

theorem ladder_grade (n : ℕ) (i d : Bool) :
    bracket (mag n) (ladder n i d) = sign d • ladder n i d := by
  have hf := ladder_comm n i d
  have he : bracket (axis n (!i)) (ladder n i d) = 0 := by
    cases i <;> cases d <;> simp [bracket_def,axis,ladder,leftZ,rightZ,leftUp,rightUp,
      conjTranspose_kronecker,← mul_kronecker_mul]
  have hx : mag n = axis n i + axis n (!i) := by
    cases i <;> simp [mag,axis,add_comm]
  rw [hx]
  simp only [bracket_def,Matrix.add_mul,Matrix.mul_add] at he hf ⊢
  rw [sub_eq_zero.mp he,add_sub_add_right_eq_sub,hf]

theorem Letter.grade (n : ℕ) (κ : ℝ) (x : Letter) : Degree (x.value n κ) x.charge := by
  cases x with
  | hop i d =>
    rw [Degree,value,bracket_real,ladder_grade,smul_comm κ]
    cases d <;> simp [charge,shift,sign]
  | pole i =>
    have he : Commute (leftZ n) (rightZ n) := by
      show _ * _ = _ * _
      simp [leftZ,rightZ,← mul_kronecker_mul]
    rw [charge,value]
    apply Degree.zero
    cases i
    · exact (he.add_left (Commute.refl _)).smul_right _
    exact ((Commute.refl _).add_left he.symm).smul_right _

theorem gas_mag (n : ℕ) (v g : ℝ) : Commute (mag n) (gas n v g) :=
  (((mag_comm n).symm.sub_right ((Commute.refl _).smul_right _)).add_right
   ((Commute.one_right _).smul_right _)).smul_right _

end Coupled

end Exciton
