module

public import Exciton.CoupledLetter

/-! Exact charge of a harmonic and the raising direction that commutes with it. -/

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

theorem plus_stair (n : ℕ) (d : Bool) :
    plus n d = ladder n true d - ladder n false d := by
  cases d <;> simp [plus,stepUp,ladder,conjTranspose_sub]

theorem plus_comm (n : ℕ) (κ : ℝ) (d : Bool) : Commute (plus n d) (arc n κ d) := by
  have he := stair_cross n d d
  rw [bracket_def,sub_eq_zero] at he
  show _ * _ = _ * _
  rw [plus_stair,arc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul,he]

theorem plus_adj (n : ℕ) (d : Bool) : (plus n d)ᴴ = plus n (!d) := by
  cases d <;> simp [plus]

theorem plus_bracket (n : ℕ) (d : Bool) :
    bracket (plus n d)ᴴ (ladder n true d) = (-2*sign d) • axis n true := by
  rw [plus_adj,plus_stair,← ladder_bracket]
  have he := stair_cross n (!d) d
  simp only [bracket_def,Matrix.sub_mul,Matrix.mul_sub] at *
  rw [sub_eq_zero.mp he]
  abel

theorem arc_charge (n : ℕ) (κ : ℝ) (d : Bool) :
    bracket (mag n) (arc n κ d) = sign d • arc n κ d := by
  have he := axis_cross n d
  have hf := ladder_comm n true d
  have hx : mag n = axis n true + axis n false := rfl
  rw [hx,arc,bracket_real]
  simp only [bracket_def,Matrix.add_mul,Matrix.mul_add] at he hf ⊢
  rw [sub_eq_zero.mp he,add_sub_add_right_eq_sub,hf,smul_comm]

theorem power_charge (n : ℕ) (κ : ℝ) (d : Bool) (m : ℕ) :
    bracket (mag n) (arc n κ d ^ m) = ((m:ℝ)*sign d) • arc n κ d ^ m := by
  induction m with
  | zero => simp [bracket_def]
  | succ m ih =>
    rw [pow_succ,bracket_mul,ih,arc_charge,Matrix.smul_mul,Matrix.mul_smul,Nat.cast_succ]
    module

theorem cas_oriented (n : ℕ) (d : Bool) :
    cas n = (plus n d)ᴴ * plus n d + mag n * mag n + sign d • mag n := by
  cases d
  · rw [cas_back]
    simp [plus,sign,sub_eq_add_neg]
  simp [cas,plus,sign]

end Coupled

end Exciton
