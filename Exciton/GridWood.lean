module

public import Exciton.GridFrame

/-! The integer position of every tree vertex, including the two off-axis arms and all leaves. -/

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

def mark (s j : ℕ) : ℤ := 2*(start s j:ℤ)-1

omit [NeZero r] [NeZero s] in
theorem marks_apart (h : Wide s r) (hi : i < j) : mark s i + 32 ≤ mark s j := by
  have he := starts (s:=s) hi
  unfold mark
  have hs := h.1
  omega

omit [NeZero r] in
theorem mark_limits (h : Wide s r) (l : Fin (2*r)) :
    15 ≤ mark s l.val ∧ mark s l.val ≤ reach s r - 17 := by
  have he := (before_end (s:=s) l).2
  have hh : s ≤ start s l.val := Nat.le_add_right ..
  have hs := h.1
  unfold mark reach hub
  omega

omit [NeZero s] [NeZero r] in
theorem mark_hub (h : Wide s r) (l : ℕ) :
    mark s l ≤ hub s r - 17 ∨ hub s r + 15 ≤ mark s l := by
  have hs := h.1
  have he := end_eq s r
  unfold mark
  rcases lt_or_ge l r with hl|hl
  · have hh : start s l + s ≤ mid s r := by
      unfold start mid
      nlinarith
    omega
  have hh : mid s r + s ≤ start s l := by
    unfold start mid
    nlinarith
  omega

def spine (s r : ℕ) (a : Arm d) (t : ℤ) : Spot :=
  match a.1.1 with
  | .x => ⟨place a.2 t, 0, 0⟩
  | .y => ⟨place a.2 (hub s r), t, 0⟩
  | .z => ⟨0, 0, place a.2 t⟩

def budAt (s r : ℕ) (a : Arm d) (t : ℤ) : Spot :=
  match a.1.1 with
  | .x => ⟨place a.2 t, 1, 0⟩
  | .y => ⟨place a.2 (hub s r+1), t, 0⟩
  | .z => ⟨0, 1, place a.2 t⟩

def zero : Spot := ⟨0,0,0⟩

def position (x : Wood d s r) : Spot :=
  match x with
  | .inl (.inl none) => zero
  | .inl (.inl (some (a,k))) => spine s r a (2*(k.val:ℤ)+2)
  | .inr (a,k) => spine s r a (2*(k.val:ℤ)+1)
  | .inl (.inr (a,l)) => budAt s r a (mark s l.val)

omit [NeZero s] [NeZero r] in
@[simp] theorem origin_pos : position (d:=d) (s:=s) (r:=r) (stem (T:=Shaft (Arm d) s r) (K:=Bud (Arm d) r) none) =
    zero := rfl

omit [NeZero s] [NeZero r] in
theorem stem_pos (a : Arm d) (k : Fin (len s r)) : position (d:=d) (s:=s) (r:=r) (stem (some (a,k))) =
    spine s r a (2*(k.val:ℤ)+2) := rfl
omit [NeZero s] [NeZero r] in
theorem joint_pos (a : Arm d) (k : Fin (len s r)) :
    position (d:=d) (s:=s) (r:=r) (joint (a,k)) = spine s r a (2*(k.val:ℤ)+1) := rfl

omit [NeZero s] [NeZero r] in
theorem leaf_pos (a : Arm d) (j : Fin (2*r)) :
    position (d:=d) (s:=s) (r:=r) (leaf (a,j)) = budAt s r a (mark s j.val) := rfl

end Atlas

end Exciton
