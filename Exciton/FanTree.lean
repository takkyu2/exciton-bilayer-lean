module

public import Exciton.FanSize
public import Exciton.TreeMirror
public import Exciton.TreeTips

/-! A concrete branched decorated tree with arbitrarily many regularly spaced leaves. -/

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

def origin (s r : ℕ) [NeZero s] [NeZero r] (i : A) : Option (Shaft A s r) :=
  (D.base i).map (fun j => (j,center s r))

def parent (x : Shaft A s r) : Option (Shaft A s r) :=
  if h : x.2.val = 0 then D.origin s r x.1
  else some (x.1,⟨x.2.val-1,by have := x.2.isLt; omega⟩)

def height : Option (Shaft A s r) → ℕ
  | none => 0
  | some x => (if (D.base x.1).isSome then mid s r else 0) + (x.2.val + 1)

omit [Fintype A] [DecidableEq A] in
theorem origin_height (i : A) :
    D.height (D.origin s r i) = if (D.base i).isSome then mid s r else 0 := by
  unfold origin
  cases he : D.base i with
  | none => rfl
  | some j => simp [height,D.main i j he,center_eq]

omit [Fintype A] [DecidableEq A] in
theorem climbs (x : Shaft A s r) : D.height (some x) = D.height (D.parent x) + 1 := by
  unfold parent
  split
  · rw [D.origin_height,height]
    omega
  simp only [height]
  omega

def tree (s r : ℕ) [NeZero s] [NeZero r] : Tree (Shaft A s r) (Bud A r) where
  parent := D.parent
  height := D.height
  climbs := D.climbs
  pin l := (l.1,peg s l.2)
  distinct := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    simp only [Prod.mk.injEq,peg_injective.eq_iff] at h
    exact Prod.ext h.1 h.2

omit [DecidableEq A] in
theorem arm_count (s r : ℕ) : Fintype.card (Shaft A s r) = Fintype.card A * len s r := by
  simp [Shaft]
omit [DecidableEq A] in
theorem leaf_count (r : ℕ) : Fintype.card (Bud A r) = Fintype.card A * (2*r) := by
  simp [Bud]

theorem spin_count (s r : ℕ) :
    Fermi.width (majority (Shaft A s r) (Bud A r)) = (Fintype.card A:ℝ) * (2*r) + 1 := by
  rw [Blocks.tree_width,leaf_count]
  push_cast; rfl

end Fan

end Grove

end Exciton
