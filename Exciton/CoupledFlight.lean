module

public import Exciton.CoupledLetter
public import Exciton.CoupledRotate

/-! Time-ordered spin words with arbitrary imaginary gaps in the complex-time exponents. -/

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

abbrev Moment := Letter × ℝ

def flight (n : ℕ) (v g κ : ℝ) : List Moment → Mat (Pair n)
  | [] => 1
  | (x,t)::w => x.value n κ * turn (gas n v g) (flight n v g κ w) t

def amp (v κ : ℝ) (w : List Moment) := (w.map (fun p => p.1.signal v κ)).prod
def order (w : List Moment) := (w.map (fun p => p.1.charge)).sum
def duration (w : List Moment) := (w.map (fun p => |p.2|)).sum
def target (n : ℕ) (v κ : ℝ) (w : List Moment) :=
  amp v κ w • wave n κ (order w)

theorem order_abs (w : List Moment) : (order w).natAbs ≤ w.length := by
  induction w with
  | nil => simp [order]
  | cons p w ih =>
    rw [show order (p::w) = p.1.charge + order w by simp [order],List.length_cons]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add p.1.abs_charge ih).trans_eq (add_comm ..))

theorem duration_ge (w : List Moment) : 0 ≤ duration w := by
  induction w with
  | nil => simp [duration]
  | cons p w ih =>
    rw [show duration (p::w) = |p.2| + duration w by simp [duration]]
    exact add_nonneg (abs_nonneg _) ih

theorem amp_cons (v κ : ℝ) (p : Moment) (w : List Moment) :
    amp v κ (p::w) = p.1.signal v κ * amp v κ w := by simp [amp]

theorem order_cons (p : Moment) (w : List Moment) :
    order (p::w) = order w + p.1.charge := by simp [order,add_comm]

theorem turn_sub (H A B : Mat I) (t : ℝ) :
    turn H (A-B) t = turn H A t - turn H B t := by
  rw [turn,Matrix.mul_sub,Matrix.sub_mul,turn,turn]

theorem turn_smul (H A : Mat I) (t r : ℝ) :
    turn H (r • A) t = r • turn H A t := by
  rw [turn,Matrix.mul_smul,Matrix.smul_mul,turn]

theorem Zone.amp_norm (h : Zone n v g κ) (w : List Moment) :
    |amp v κ w| ≤ 2^w.length := by
  induction w with
  | nil => simp [amp]
  | cons p w ih =>
    rw [amp_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h.signal_norm _) ih (abs_nonneg _) zero_le_two

end Coupled

end Exciton
