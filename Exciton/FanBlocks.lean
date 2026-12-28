module

public import Exciton.FanLabel

/-! A disjoint interval labelling for all ordinary vertices, including secondary arms. -/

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

omit [Fintype A] [DecidableEq A] in
theorem hub_ne (i : A) (l : Fin (2*r)) : D.hub r i ≠ some (i,l) := by
  unfold hub
  cases he : D.base i with
  | none => simp
  | some j =>
    have hn : j ≠ i := by
      rintro rfl
      cases (he.symm.trans (D.main _ _ he))
    simp [hn]

omit [Fintype A] [DecidableEq A] in
theorem fresh (i : A) (l : Fin (2*r)) :
    D.label (some (i,peg s l)) = some (i,l) := by
  rw [label,peg_eq,D.of_interval (l:=l)]
  exact ⟨le_rfl,lt_add_of_pos_right _ (by have := NeZero.pos s; omega)⟩

omit [Fintype A] [DecidableEq A] in
theorem line (i : A) (k : Fin (len s r)) (h : (i,k) ∉ Set.range (D.tree s r).pin) :
    D.label (some (i,k)) = D.label (D.parent (i,k)) := by
  have he (l : Fin (2*r)) : k.val + 1 ≠ start s l.val := by
    intro hc
    apply h
    refine ⟨(i,l),?_⟩
    change (i,peg s l) = (i,k)
    have hh := peg_eq (s:=s) l
    rw [show peg s l = k from Fin.ext (by omega)]
  rw [D.label_parent,label,rule,mark_prev k.isLt he]
  rfl

def blocks (s r : ℕ) [NeZero s] [NeZero r] : Blocks (D.tree s r) where
  label := D.label
  root := rfl
  fresh := fun ⟨i,l⟩ => D.fresh i l
  same := fun ⟨i,k⟩ h => D.line i k h

omit [Fintype A] [DecidableEq A] in
theorem rule_cases {k : ℕ} (hk : k ≤ len s r) (i : A) :
    (k < s ∧ D.rule s r i k = D.hub r i) ∨
      ∃ l : Fin (2*r), InBlock s k l ∧ D.rule s r i k = some (i,l) := by
  rcases lt_or_ge k s with h|h
  · exact .inl ⟨h,D.of_begin h⟩
  obtain ⟨l,hl⟩ := covers h hk
  exact .inr ⟨l,hl,D.of_interval hl⟩

end Fan

end Grove

end Exciton
