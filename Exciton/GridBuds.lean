module

public import Exciton.GridWood

/-! Leaf separations, including the main-axis columns on each side of a branch. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

omit [NeZero r] in
theorem root_bud (h : Wide s r) (a : Arm d) (l : Fin (2*r)) :
    1 < taxi zero (budAt s r a (mark s l.val)) := by
  have ht := (mark_limits h l).1
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases i <;> cases b <;> simp [taxi,zero,budAt,place,abs_eq_max_neg] <;> omega

set_option maxHeartbeats 1600000 in
omit [NeZero r] in
theorem pin_only (h : Wide s r) (ht : 0 < t)
    (he : taxi (budAt s r a (mark s j₀.val)) (spine s r a' t) ≤ 1) :
    a = a' ∧ t = mark s j₀.val := by
  have hh := hub_min h
  have hm := (mark_limits h j₀).1
  have hx := mark_hub h j₀.val
  obtain ⟨⟨i,hi⟩,b⟩ := a
  obtain ⟨⟨j,hj⟩,u⟩ := a'
  cases i <;> cases j <;> cases b <;> cases u <;>
    simp [Prod.mk.injEq,Subtype.ext_iff,taxi,budAt,spine,place,abs_eq_max_neg] at he ⊢ <;> omega

set_option maxHeartbeats 1600000 in
omit [NeZero r] in
theorem bud_near (h : Wide s r)
    (he : taxi (budAt s r a (mark s j₀.val)) (budAt s r a' (mark s j₁.val)) ≤ 1) :
    a = a' ∧ j₀ = j₁ := by
  have hh := hub_min h
  have hm := (mark_limits h j₀).1
  have hn := (mark_limits h j₁).1
  suffices h₁ : a = a' ∧ |mark s j₀.val-mark s j₁.val| ≤ 1 by
    refine ⟨h₁.1, Fin.ext ?_⟩
    have ht := abs_le.mp h₁.2
    rcases lt_trichotomy j₀.val j₁.val with hl|hl|hl
    · have := marks_apart h hl
      omega
    · exact hl
    have := marks_apart h hl
    omega
  obtain ⟨⟨i,hi⟩,b⟩ := a
  obtain ⟨⟨j,hj⟩,u⟩ := a'
  cases i <;> cases j <;> cases b <;> cases u <;>
    simp [Subtype.ext_iff,taxi,budAt,place,abs_eq_max_neg] at he ⊢ <;> omega

end Atlas

end Exciton
