module

public import Exciton.GridInduced

/-! Classify the occupied columns, the four exceptional outer columns and the two types of leaf. -/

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

variable {U w : ℝ} {e f : Twig d s r}

def notch (s r : ℕ) (t : ℤ) := ∃ l : Fin (2*r), t = mark s l.val
def cross (p : Spot) := p.x = 0 ∨ p.z = 0
def rad (p : Spot) := |p.x| + |p.z|
def post (s r : ℕ) (p : Spot) := p.z = 0 ∧ |p.x| = hub s r
def band (s r : ℕ) (p : Spot) := p.z = 0 ∧ hub s r < |p.x| ∧ |p.x| ≤ hub s r + 4
def regular (s r : ℕ) (p : Spot) := cross p ∧ notch s r (rad p)
def shade (s r : ℕ) (p : Spot) :=
  (p.y = 0 ∧ cross p) ∨ post s r p ∨ (p.y = 1 ∧ regular s r p) ∨
    (p.z = 0 ∧ |p.x| = hub s r + 1 ∧ notch s r p.y)

omit [NeZero r] in
theorem notch_limits (h : Wide s r) (he : notch s r t) :
    15 ≤ t ∧ t ≤ reach s r - 17 := by
  obtain ⟨l,rfl⟩ := he
  exact mark_limits h _

omit [NeZero s] [NeZero r] in
theorem notch_far (h : Wide s r) (he : notch s r t) :
    t ≤ hub s r - 17 ∨ hub s r + 15 ≤ t := by
  obtain ⟨l,rfl⟩ := he
  exact mark_hub h _

omit [NeZero s] [NeZero r] in
theorem notch_odd (he : notch s r t) : t%2 = 1 := by
  obtain ⟨l,rfl⟩ := he
  unfold mark
  omega

omit [NeZero s] [NeZero r] in
theorem mark_spine (h : Wide s r) (a : Arm d) (t : ℤ) :
    shade s r (spine s r a t) := by
  have hh := hub_min h
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases i <;> cases b <;> simp [shade,cross,post,spine,place,abs_of_nonneg (show 0 ≤ hub s r by omega)]

omit [NeZero r] in
theorem mark_bud (h : Wide s r) (a : Arm d) (l : Fin (2*r)) :
    shade s r (budAt s r a (mark s l.val)) := by
  have hh := hub_min h
  have hm := (mark_limits h l).1
  have ht : notch s r (mark s l.val) := ⟨l,rfl⟩
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases i <;> cases b <;> simp [shade,cross,budAt,regular,rad,place,ht,
    abs_of_nonneg (show 0 ≤ mark s l.val by omega),
    abs_of_nonneg (show 0 ≤ hub s r + 1 by omega)]
  exact Or.inr (Or.inr (Or.inr (by rw [abs_eq_max_neg]; omega)))

omit [NeZero r] in
theorem mapped (h : Wide s r) (hp : MapOf d s r p) : shade s r p := by
  rcases hp with rfl|⟨a,t,_,_,rfl⟩|⟨a,l,rfl⟩
  · exact .inl ⟨rfl,.inl rfl⟩
  · exact mark_spine h _ _
  exact mark_bud h _ _

end Atlas

end Exciton
