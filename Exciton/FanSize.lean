module

public import Exciton.TreeCharge

/-! Intervals for the subdivided arms with even leaf spacing 2s and 2r leaves per arm. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

/-- Main arms have no parent arm. Each other arm grows from the middle of a main arm. -/
structure Fan (A : Type) where
  base : A → Option A
  main : ∀ i j, base i = some j → base j = none

namespace Fan
variable (D : Fan A) {i j : A}

def len (s r : ℕ) := 4*s*r
def mid (s r : ℕ) := 2*s*r
def start (s n : ℕ) := s + 2*s*n

abbrev Shaft (A : Type) (s r : ℕ) := A × Fin (len s r)
abbrev Bud (A : Type) (r : ℕ) := A × Fin (2*r)

theorem middle (s r : ℕ) [NeZero s] [NeZero r] :
    0 < mid s r ∧ mid s r ≤ len s r := by
  have hs := NeZero.pos s
  have hr := NeZero.pos r
  unfold mid len
  exact ⟨by positivity,by nlinarith [show 0 ≤ s*r by omega]⟩

omit [NeZero r] in
theorem before_end (l : Fin (2*r)) :
    0 < start s l.val ∧ start s l.val + s ≤ len s r := by
  have h := Nat.mul_le_mul_left (2*s) (show l.val+1 ≤ 2*r from l.isLt)
  have hs := NeZero.pos s
  unfold start len
  exact ⟨by positivity,by nlinarith⟩

omit [NeZero s] in
theorem start_next (l : ℕ) : start s (l+1) = start s l + 2*s := by
  unfold start
  ring

omit [NeZero s] in
theorem starts {i j : ℕ} (h : i < j) : start s i + 2*s ≤ start s j := by
  rw [← start_next]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem start_lt {i j : ℕ} (h : i < j) : start s i < start s j := by
  have hh := starts (s:=s) h
  have hs := NeZero.pos s
  omega

def peg (s : ℕ) [NeZero s] (l : Fin (2*r)) : Fin (len s r) :=
  ⟨start s l.val - 1,by have := before_end (s:=s) l; omega⟩

omit [NeZero r] in
theorem peg_eq (l : Fin (2*r)) : (peg s l).val + 1 = start s l.val := by
  unfold peg
  simp only
  have := before_end (s:=s) l
  omega

omit [NeZero r] in
theorem peg_injective : Function.Injective (peg s (r:=r)) := by
  intro l k he
  have hc := peg_eq (s:=s) l
  rw [he,peg_eq] at hc
  apply Fin.ext
  exact StrictMono.injective (fun _ _ h => start_lt h : StrictMono (start s)) hc.symm

def center (s r : ℕ) [NeZero s] [NeZero r] : Fin (len s r) :=
  ⟨mid s r - 1,by have := middle s r; omega⟩

theorem center_eq : (center s r).val + 1 = mid s r := by
  simp only [center]
  have := middle s r
  omega

end Fan

end Grove

end Exciton
