module

public import Exciton.FanBalance

/-! Integer coordinates for one half of the two- or three-dimensional mirror cell. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

inductive Dir | x | y | z deriving Fintype, DecidableEq, Repr
def Allowed (d : Bool) (i : Dir) := i ≠ Dir.z ∨ d = true
instance (d : Bool) (i : Dir) : Decidable (Allowed d i) := by unfold Allowed; infer_instance
abbrev Axis (d : Bool) := {i : Dir // Allowed d i}
abbrev Arm (d : Bool) := Axis d × Bool

def xDir (d : Bool) : Axis d := ⟨.x,.inl (by decide)⟩
def yDir (d : Bool) : Axis d := ⟨.y,.inl (by decide)⟩
theorem xy (d : Bool) : xDir d ≠ yDir d := by simp [xDir,yDir]

instance (d : Bool) : Nonempty (Axis d) := ⟨xDir d⟩

theorem dimension (d : Bool) : Fintype.card (Axis d) = if d then 3 else 2 := by
  cases d <;> decide

theorem dim_le (d : Bool) : Fintype.card (Axis d) ≤ 3 := by
  rw [dimension]; split <;> decide

abbrev motif (d : Bool) := axes (xy d)
abbrev Wood (d : Bool) (s r : ℕ) := Site (Arm d) s r
abbrev Twig (d : Bool) (s r : ℕ) := Wire (Arm d) s r

structure Spot where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

@[ext] theorem Spot.ext {p q : Spot} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) :
    p=q := by cases p; cases q; simp_all

def taxi (p q : Spot) : ℤ := |p.x-q.x| + |p.y-q.y| + |p.z-q.z|
theorem taxi_comm (p q : Spot) : taxi p q = taxi q p := by
  unfold taxi
  rw [abs_sub_comm p.x,abs_sub_comm p.y,abs_sub_comm p.z]
theorem taxi_zero {p q : Spot} : taxi p q = 0 ↔ p=q := by
  constructor
  · simp only [taxi,abs_eq_max_neg]
    intro h
    ext <;> omega
  rintro rfl; simp [taxi]

def place (b : Bool) (k : ℤ) : ℤ := if b then k else -k
def hub (s r : ℕ) : ℤ := len s r
def reach (s r : ℕ) : ℤ := 2 * hub s r
def Wide (s r : ℕ) := 8 ≤ s ∧ 1 ≤ r

omit [NeZero s] in
theorem wide (hs : 8 ≤ s) (r : ℕ) [NeZero r] : Wide s r := ⟨hs,NeZero.pos r⟩

omit [NeZero s] [NeZero r] in
theorem hub_min (h : Wide s r) : 32 ≤ hub s r := by
  have hr := h.2
  have hs := h.1
  unfold hub len
  exact_mod_cast (show 32 ≤ 4*s*r by nlinarith)

theorem end_eq (s r : ℕ) : 2*(mid s r:ℤ) = hub s r := by
  unfold hub mid len
  push_cast
  ring

def Fits (d : Bool) (s r : ℕ) (p : Spot) :=
  |p.x| ≤ reach s r ∧ 0 ≤ p.y ∧ p.y ≤ reach s r ∧
    |p.z| ≤ reach s r ∧ (d = false → p.z = 0)

end Atlas

end Exciton
