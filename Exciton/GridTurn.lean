module

public import Exciton.GridSolo

/-! The two horizontal matchings around a post. -/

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

open Classical in
def radiusOK (leaf : Prop) (c : ℤ) :=
  (-4 ≤ c ∧ c ≤ -1) ∨ (if leaf then 2 ≤ c ∧ c ≤ 3 else 1 ≤ c ∧ c ≤ 4)

open Classical in
def turn (leaf : Prop) (c : ℤ) : ℤ :=
  if c < 0 then -jump (-c) else if leaf then 5-c else jump c

theorem turn_lemma {leaf : Prop} (h : radiusOK leaf t) :
    radiusOK leaf (turn leaf t) ∧ turn leaf (turn leaf t) = t ∧ |t-turn leaf t| = 1 := by
  unfold radiusOK at h ⊢
  unfold turn jump
  rw [abs_eq_max_neg]
  split_ifs at * <;> omega

def offset (s r : ℕ) (p : Spot) := |p.x| - hub s r

def shifted (s r : ℕ) (p : Spot) (t : ℤ) : Spot :=
  ⟨place (signAt p.x) (hub s r+t), p.y, p.z⟩

def sideways (s r : ℕ) (p : Spot) :=
  shifted s r p (turn (notch s r p.y) (offset s r p))

omit [NeZero s] [NeZero r] in
theorem guard_turn (hp : vacant d s r p) (hb : belt s r p) :
    radiusOK (notch s r p.y) (offset s r p) := by
  obtain ⟨hz,hx,hd⟩ := (belt_iff _ _ _).mp hb
  rw [abs_eq_max_neg] at hd
  unfold radiusOK offset
  split
  next hn =>
    have h₁ : |p.x| ≠ hub s r + 1 := fun he => hp.2.1 (.inr (.inr (.inr ⟨hz,he,hn⟩)))
    have h₂ : |p.x| ≠ hub s r + 4 := fun he => hp.2.2 (.inr (.inl ⟨hz,he,hn⟩))
    omega
  omega

end Atlas

end Exciton
