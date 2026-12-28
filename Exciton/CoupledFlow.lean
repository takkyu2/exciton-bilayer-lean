module

public import Exciton.CoupledWord

/-! Writing ordered imaginary gaps as real-time evolution followed by one scalar duration. -/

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

theorem evol_add (H : Mat I) (z w : ℂ) : evol H (z+w) = evol H z * evol H w := by
  rw [evol,evol,evol,add_smul,Matrix.exp_add_of_commute _ _
    (((Commute.refl _).smul_left _).smul_right _)]

@[simp] theorem evol_zero (H : Mat I) : evol H 0 = 1 := by simp [evol]
@[simp] theorem evol_one (H : Mat I) : evol H 1 = exp H := by simp [evol]

theorem flow_cancel (H A : Mat I) (t s : ℝ) :
    turn H A t * evol H ((t+s:ℝ)*Complex.I) =
      evol H (t*Complex.I) * (A * evol H (s*Complex.I)) := by
  rw [turn,Matrix.mul_assoc,← evol_add,Complex.ofReal_add,add_mul,neg_add_cancel_left,
    Matrix.mul_assoc]

def raw (n : ℕ) (v g κ : ℝ) (w : List Moment) :=
  (w.map (fun p => p.1.value n κ * evol (gas n v g) (p.2*Complex.I))).prod

def signed (w : List Moment) := (w.map Prod.snd).sum

theorem unwind (w : List Moment) :
    flight n v g κ w * evol (gas n v g) (signed w * Complex.I) = raw n v g κ w := by
  induction w with
  | nil => simp [raw,signed,flight]
  | cons p w ih =>
    rcases p with ⟨x,t⟩
    rw [flight,show signed ((x,t)::w) = t+signed w by simp [signed],
      Matrix.mul_assoc,flow_cancel,ih]
    simp only [raw,List.map_cons,List.prod_cons,Matrix.mul_assoc]

theorem closed_time (w : List Moment) (hw : signed w = 0) :
    raw n v g κ w = flight n v g κ w := by
  rw [← unwind,hw,Complex.ofReal_zero,zero_mul,evol_zero,Matrix.mul_one]

end Coupled

end Exciton
