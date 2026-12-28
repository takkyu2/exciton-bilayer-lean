module

public import Exciton.Book

/-! Moving changes of basis through the gates of a cyclic trace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
open Weak
variable {t : ℝ} {U Y Δ F : Fin n → Mat I} {D : Fin (n+1) → Mat I}

theorem row_through {Y X : Fin n → Mat I} (D : Fin (n+1) → Mat I)
    (h : ∀ j : Fin n, D j.castSucc * X j = Y j * D j.succ) :
    D 0 * Cascade.row X = Cascade.row Y * D (Fin.last n) := by
  induction n with
  | zero => simp [Cascade.row]
  | succ n ih =>
    rw [Cascade.row,Cascade.row,← Matrix.mul_assoc]
    erw [h 0,Matrix.mul_assoc]
    have he := ih (X:=Fin.tail X) (Y:=Fin.tail Y) (Fin.tail D) (fun j => h j.succ)
    exact congrArg (Y 0 * ·) he |>.trans (Matrix.mul_assoc _ _ _).symm

def across (D : Fin (n+1) → Mat I) : Fin n → Mat I := fun j => D j.succ

structure Sewing (C : Mat I) (U : Fin n → Mat I) (A : Mat I)
    (D : Fin (n+1) → Mat I) : Prop where
  cyclic : D 0 = D (Fin.last n)
  first : Commute (D 0) C
  shift : ∀ j : Fin n, Through (U j) (D j.castSucc) (D j.succ)
  free : ∀ j : Fin n, Commute (D j.succ) A

theorem turn_slide (S Y : Mat I) : exp S * Y = actBy S Y * exp S := by
  have e := turn_inverse (-S)
  rw [neg_neg] at e
  rw [actBy,Matrix.mul_assoc _ (exp (-S)),e,Matrix.mul_one]

theorem Sewing.turn (h : Sewing C U A D) (τ t : ℝ) (Y : Fin n → Mat I) (z : ℂ) :
    book C U A τ t (turning (across D) Y z) = book C U A τ t Y := by
  let X (Y : Fin n → Mat I) (j : Fin n) := leaf (U j) A τ t (Y j)
  let Y' := turning (across D) Y z
  let R := fun j => exp (z • D j)
  have he : R 0 * Cascade.row (X Y) = Cascade.row (X Y') * R (Fin.last n) := by
    apply row_through
    intro j
    have ha : Through (R j.succ) A A := ((h.free j).smul_left z).exp_left.symm.eq
    have hy : Through (R j.succ) (Y' j) (Y j) := (turn_slide _ _).symm
    have hv := ((ha.add (hy.real t)).real (-τ)).exp
    have hg : R j.castSucc * U j = U j * R j.succ := ((h.shift j).smul z).exp
    unfold X leaf
    rw [← Matrix.mul_assoc,hg,Matrix.mul_assoc,← hv,Matrix.mul_assoc]
  have hb : R (Fin.last n) = R 0 := congrArg (fun b : Mat I => exp (z • b)) h.cyclic.symm
  rw [hb] at he
  have hc : R 0 * C = C * R 0 := (h.first.smul_left z).exp_left.eq
  change (C * Cascade.row (X Y')).trace = (C * Cascade.row (X Y)).trace
  let T := exp (-(z • D 0))
  have ht : R 0 * T = 1 := turn_inverse _
  have h' : Cascade.row (X Y') = R 0 * Cascade.row (X Y) * T := by
    rw [he,Matrix.mul_assoc,ht,Matrix.mul_one]
  have ht' : T * R 0 = 1 := by simpa [T,R] using turn_inverse (-(z • D 0))
  rw [h',← Matrix.mul_assoc,← Matrix.mul_assoc,← hc,Matrix.mul_assoc (R 0) C,
    Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc,ht',Matrix.mul_one]


end Ribbon

end Exciton
