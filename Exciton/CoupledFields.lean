module

public import Exciton.CoupledRms

/-! The two longitudinal components and both directions of pair transfer. -/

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

/-- The first Boolean chooses left (true) or right. The second, raising (true) or lowering. -/
def axis (n : ℕ) (i : Bool) := if i then leftZ n else rightZ n
def ladder (n : ℕ) (i d : Bool) :=
  let X := if i then leftUp n else rightUp n
  if d then X else Xᴴ

def sign (d : Bool) : ℝ := if d then 1 else -1
def plus (n : ℕ) (d : Bool) := if d then stepUp n else (stepUp n)ᴴ

theorem axis_adj (n : ℕ) (i : Bool) : (axis n i).IsHermitian := by
  cases i <;> simp [axis,leftZ,rightZ,IsHermitian,conjTranspose_kronecker,(zed_adj _).eq]

theorem ladder_adj (n : ℕ) (i d : Bool) : (ladder n i d)ᴴ = ladder n i (!d) := by
  cases d <;> simp [ladder]

theorem axis_norm (n : ℕ) (i : Bool) : ‖axis n i‖ ≤ n+1 := by
  cases i
  · exact (right_norm n).2
  exact (left_norm n).2

theorem ladder_norm (n : ℕ) (i d : Bool) : ‖ladder n i d‖ ≤ n+1 := by
  cases i <;> cases d <;> simp only [ladder,ite_true,ite_false,Bool.false_eq_true,
    l2_opNorm_conjTranspose] <;> exact (by first | exact (left_norm n).1 | exact (right_norm n).1)

theorem ladder_square (n : ℕ) (i d : Bool) :
    (ladder n i d)ᴴ * ladder n i d =
      height n • (1:Mat (Pair n)) - axis n i * axis n i - sign d • axis n i := by
  cases i <;> cases d <;>
    simp only [ladder,axis,sign,Bool.false_eq_true,ite_true,ite_false,conjTranspose_one,
      conjTranspose_conjTranspose,Matrix.mul_one,neg_smul,one_smul,
      leftUp,rightUp,leftZ,rightZ,conjTranspose_kronecker,
      ← mul_kronecker_mul,raise_lower,lower_raise,kron_sub_left,kron_sub_right,add_kronecker,
      kronecker_add,smul_kronecker,kronecker_smul,one_kronecker_one] <;> abel

theorem ladder_side (n : ℕ) (i d : Bool) :
    ladder n i d = ladder n true d ∨ ladder n i d = ladder n true d - plus n d := by
  cases i
  · right
    cases d <;> simp [ladder,plus,stepUp,conjTranspose_sub]
  exact .inl rfl

theorem ladder_comm (n : ℕ) (i d : Bool) :
    bracket (axis n i) (ladder n i d) = sign d • ladder n i d := by
  have h : zed n * (raise n)ᴴ = (raise n)ᴴ * zed n - (raise n)ᴴ := by
    have hh := congrArg Matrix.conjTranspose (rise_grade n)
    rw [conjTranspose_mul,conjTranspose_add,conjTranspose_mul,(zed_adj _).eq] at hh
    exact eq_sub_of_add_eq hh.symm
  cases i <;> cases d <;>
    simp only [bracket_def,ladder,axis,sign,leftZ,leftUp,rightZ,rightUp,Bool.false_eq_true,
      ite_true,ite_false,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      Matrix.mul_one,h,rise_grade,add_kronecker,kronecker_add,kron_sub_left,
      kron_sub_right,neg_smul,one_smul] <;> abel

end Coupled

end Exciton
