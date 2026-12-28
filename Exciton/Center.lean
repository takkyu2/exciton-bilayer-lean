module

public import Exciton.MolecularModel

/-! The number term and the reference energy give only a scalar at the prescribed filling. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

open NormedSpace
open scoped Matrix.Norms.Operator

theorem exp_scalar {I : Type} [Fintype I] [DecidableEq I] (a : ℝ) :
    exp (a • (1 : Mat I)) = (Real.exp a) • (1 : Mat I) := by
  have hA := expSeries_hasSum_exp (𝕂 := ℝ) (a • (1 : Mat I))
  have hB := (expSeries_hasSum_exp (𝕂 := ℝ) a).smul_const (1 : Mat I)
  rw [Real.exp_eq_exp_ℝ]
  apply hA.unique
  apply hB.congr_fun
  intro n
  simp only [expSeries_apply_eq,smul_pow,one_pow,smul_smul,smul_eq_mul]

variable {X : Type} [Fintype X] [DecidableEq X]

variable {E : Type} [Fintype E] {g : Net X E}

def offset (d : Pairing X) : ℝ := 2 * (potential d * headCount d - (refEnergy d:ℝ))

def centered (d : Pairing X) (g : Net X E) (U : ℝ) (A B : E → ℝ) :=
  molecular d g U A B + potential d • (countOp d false + countOp d true) -
    (2 * (refEnergy d:ℂ)) • (1 : Mat (Space X))

theorem count_select (d : Pairing X) (b : Bool) :
    select d 0 * countOp d b = (headCount d:ℂ) • select d 0 := by
  rw [count_diag,select,diagonal_mul_diagonal,← diagonal_smul]
  congr 1
  ext s
  by_cases h : qsum d s = 0 <;> cases b <;> simp [h,read]

theorem shift_through (d : Pairing X) (g : Net X E) (U : ℝ) (A B : E → ℝ) :
    Through (select d 0) (molecular d g U A B + offset d • (1 : Mat (Space X)))
      (centered d g U A B) := by
  rw [Through,centered,Matrix.add_mul,Matrix.smul_mul,one_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_smul,Matrix.mul_add,count_select,count_select,Matrix.mul_smul,mul_one,(molecular_moves d g U A B).comm 0 |>.eq]
  simp only [offset,← Complex.coe_smul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]
  module

theorem shift_factor (d : Pairing X) (g : Net X E) (U β : ℝ) (A B : E → ℝ) :
    select d 0 * exp (β • centered d g U A B) =
      (Real.exp (β*offset d)) • (select d 0 * exp (β • molecular d g U A B)) := by
  have he := ((shift_through d g U A B).real β).exp
  rw [Through,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
    ((Commute.one_right _).smul_right _),exp_scalar,Matrix.mul_smul,mul_one,Matrix.smul_mul] at he
  rw [← he]
  exact congrArg ((Real.exp (β*offset d)) • ·)
    (((molecular_moves d g U A B).real β).comm 0).exp_left.eq

theorem centered_partition (hg : Proper g) (d : Pairing X) (U β : ℝ) (A B : E → ℝ) :
    traceAt d 0 (exp (β • centered d g U A B)) =
      (Real.exp (β*offset d):ℂ) * (Z g (headCount d) U β A B:ℂ) := by
  rw [partition_eq hg,traceAt,shift_factor,trace_smul,Complex.real_smul]
  rfl

theorem centered_G (hg : Proper g) (d : Pairing X) (U β : ℝ) (A : E → ℝ) (x y : X) :
    G g (headCount d) U β A x y =
      traceAt d 0 (exp (β • centered d g U A A) * insertion d x y) /
      traceAt d 0 (exp (β • centered d g U A A)) := by
  rw [correlation_eq hg]
  simp only [traceAt,← Matrix.mul_assoc,shift_factor,Matrix.smul_mul,trace_smul,Complex.real_smul]
  exact (mul_div_mul_left _ _ (show (Real.exp (β * offset d) : ℂ) ≠ 0 by
    exact_mod_cast (Real.exp_pos _).ne')).symm

end Orbital
end Exciton
