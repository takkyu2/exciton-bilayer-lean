module

public import Exciton.FanTree
public import Exciton.FanIntervals

/-! Labelling the arm intervals and the component at each branching site. -/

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

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

def hub (r : ℕ) [NeZero r] (i : A) : Option (Bud A r) :=
  (D.base i).map fun j => (j,⟨r-1,by have := NeZero.pos r; omega⟩)

def rule (s r : ℕ) [NeZero r] (i : A) (k : ℕ) : Option (Bud A r) :=
  match mark s r k with
  | none => D.hub r i
  | some l => some (i,l)

def label : Option (Shaft A s r) → Option (Bud A r)
  | none => none
  | some (i,k) => D.rule s r i (k.val+1)

omit [Fintype A] [DecidableEq A] [NeZero s] in
theorem of_interval {k : ℕ} (h : InBlock s k l) :
    D.rule s r i k = some (i,l) := by
  rw [rule,mark_in h]

omit [Fintype A] [DecidableEq A] [NeZero s] in
theorem of_begin {k : ℕ} (h : k < s) :
    D.rule s r i k = D.hub r i := by
  rw [rule,mark_out h]

theorem center_interval :
    InBlock s (mid s r) (⟨r-1,by have := NeZero.pos r; omega⟩ : Fin (2*r)) := by
  have he : 2*s*(r-1) + 2*s = mid s r := by
    have hr := NeZero.pos r
    rw [← Nat.mul_succ,show (r-1).succ = r by omega]
    rfl
  have hs := NeZero.pos s
  simp only [InBlock,start]
  omega

omit [Fintype A] [DecidableEq A] in
theorem label_origin (i : A) :
    D.label (D.origin s r i) = D.hub r i := by
  unfold origin hub
  cases he : D.base i with
  | none => rfl
  | some j =>
    change D.rule s r j ((center s r).val+1) = _
    rw [center_eq,D.of_interval center_interval]
    rfl

omit [Fintype A] [DecidableEq A] in
theorem label_parent (i : A) (k : Fin (len s r)) :
    D.label (D.parent (i,k)) = D.rule s r i k.val := by
  simp only [parent]
  split
  · next h => rw [D.label_origin,D.of_begin (by have := NeZero.pos s; omega)]
  simp only [label,show k.val - 1 + 1 = k.val by omega]

end Fan

end Grove

end Exciton
