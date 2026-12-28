module

public import Exciton.CoupledGrade

/-! Commutator of any harmonic with the tilted Gibbs exponent, with the fluctuating factors on the right. -/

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

theorem drive_eq {Z A F : Mat I} (hc : Commute F A) (hz : bracket Z A = r • A)
    (t v : ℝ) :
    bracket (Fᴴ*F + Z*Z + t • Z - (2*v) • Z) A =
      bracket Fᴴ A * F + (2*r) • (A * (Z - v • 1)) + (r^2 + t*r) • A := by
  have h : Z*A = A*Z + r • A := by rw [← hz,bracket_def]; abel
  have h₂ : Z*Z*A = A*Z*Z + r • (A*Z) + r • (A*Z) + (r^2) • A := by
    rw [Matrix.mul_assoc,h,Matrix.mul_add,← Matrix.mul_assoc Z A,h,Matrix.add_mul,
      Matrix.smul_mul,Matrix.mul_smul,h,smul_add,smul_smul,sq]
    abel
  have h₃ : Fᴴ*F*A = Fᴴ*A*F := by rw [Matrix.mul_assoc,hc.eq,Matrix.mul_assoc]
  simp only [bracket_def,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one]
  rw [h₃,h₂,h,← Matrix.mul_assoc A Fᴴ F,← Matrix.mul_assoc A Z Z]
  module

theorem harmonics (n m : ℕ) (κ v g : ℝ) (d : Bool) :
    let A := arc n κ d ^ m
    let r := (m:ℝ)*sign d
    bracket (gas n v g) A = (-g) •
      (bracket (plus n d)ᴴ A * plus n d + (2*r) • (A * drift n v) + (r^2+sign d*r) • A) := by
  have he := drive_eq ((plus_comm n κ d).pow_right m) (power_charge n κ d m) (sign d) v
  rw [gas,cost,cas_oriented n d]
  dsimp only
  rw [drift,← he]
  have hs (B X : Mat (Pair n)) (a r : ℝ) :
      bracket (a • (B + r • (1:Mat (Pair n)))) X = a • bracket B X := by
    rw [bracket_def,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,← smul_sub,
      add_sub_add_right_eq_sub,bracket_def]
  exact hs _ _ _ _

end Coupled

end Exciton
