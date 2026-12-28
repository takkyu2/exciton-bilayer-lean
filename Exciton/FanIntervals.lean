module

public import Exciton.FanSize

/-! The arm blocks, counted from a half-length root interval. -/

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

def InBlock (s k : ℕ) (l : Fin (2*r)) := start s l.val ≤ k ∧ k < start s l.val + 2*s

omit [NeZero r] [NeZero s] in
theorem unique {k : ℕ} {j : Fin (2*r)} (hl : InBlock s k l) (hj : InBlock s k j) :
    l = j := by
  apply Fin.ext
  rcases lt_trichotomy l.val j.val with h|h|h
  · have := starts (s:=s) h
    unfold InBlock at *
    omega
  · exact h
  have := starts (s:=s) h
  unfold InBlock at *
  omega

omit [NeZero r] in
theorem covers {k : ℕ} (hk : s ≤ k) (hm : k ≤ len s r) :
    ∃ l : Fin (2*r), InBlock s k l := by
  have hs := NeZero.pos s
  have hp : 0 < 2*s := by positivity
  have he : (k-s)/(2*s) < 2*r := by
    rw [Nat.div_lt_iff_lt_mul hp]
    rw [show 2*r*(2*s) = len s r by unfold len; ring]
    omega
  refine ⟨⟨(k-s)/(2*s),he⟩,?_⟩
  have h := Nat.mod_add_div (k-s) (2*s)
  have hh := Nat.mod_lt (k-s) hp
  simp only [InBlock,start]
  omega

open Classical in
def mark (s r k : ℕ) : Option (Fin (2*r)) :=
  if h : ∃ l : Fin (2*r), InBlock s k l then some h.choose else none

omit [NeZero r] [NeZero s] in
theorem mark_in {k : ℕ} (hl : InBlock s k l) : mark s r k = some l := by
  rw [mark,dite_eq_left (show ∃ l : Fin (2*r), InBlock s k l from ⟨l,hl⟩)]
  exact congrArg some (unique (Exists.choose_spec _) hl)

omit [NeZero s] [NeZero r] in
theorem mark_out {k : ℕ} (hk : k < s) : mark s r k = none := by
  have hn : ¬∃ l : Fin (2*r), InBlock s k l := by
    rintro ⟨l,h,_⟩
    unfold start at h
    omega
  rw [mark,dite_eq_right hn]

omit [NeZero r] in
theorem mark_prev {k : ℕ} (hk : k < len s r) (hn : ∀ l : Fin (2*r), k + 1 ≠ start s l.val) :
    mark s r (k+1) = mark s r k := by
  by_cases he : k+1 < s
  · rw [mark_out he,mark_out (by omega)]
  obtain ⟨l,hl⟩ := covers (not_lt.mp he) hk
  rw [mark_in hl,mark_in (l:=l)]
  have := hn l
  unfold InBlock at *
  omega

end Fan

end Grove

end Exciton
