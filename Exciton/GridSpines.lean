module

public import Exciton.GridWood

/-! Only consecutive points on a ray and the prescribed two branch attachments can meet. -/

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

theorem spine_dist (s r : ℕ) (a : Arm d) (t v : ℤ) :
    taxi (spine s r a t) (spine s r a v) = |t-v| := by
  obtain ⟨⟨i,h⟩,b⟩ := a
  cases i <;> cases b <;> simp [taxi,spine,place,abs_eq_max_neg] <;> omega

theorem bud_dist (s r : ℕ) (a : Arm d) (t : ℤ) :
    taxi (budAt s r a t) (spine s r a t) = 1 := by
  obtain ⟨⟨i,h⟩,b⟩ := a
  cases i <;> cases b <;> simp [taxi,spine,budAt,place,abs_eq_max_neg]

def Socket (s r : ℕ) (a : Arm d) (t : ℤ) (a' : Arm d) (v : ℤ) :=
  a.1.1 = .x ∧ t = hub s r ∧ a'.1.1 = .y ∧ a.2 = a'.2 ∧ v = 1

theorem branch (s r : ℕ) (a : Arm d) (t : ℤ) (a' : Arm d) (v : ℤ)
    (h : Socket s r a t a' v) : taxi (spine s r a t) (spine s r a' v) = 1 := by
  obtain ⟨hx,rfl,hy,hb,rfl⟩ := h
  simp [taxi,spine,hx,hy,hb]

set_option maxHeartbeats 1200000 in
omit [NeZero s] [NeZero r] in
theorem spine_near (h : Wide s r) (ht : 0 < t) (hv : 0 < v)
    (he : taxi (spine s r a t) (spine s r a' v) ≤ 1) :
    a = a' ∨ Socket s r a t a' v ∨ Socket s r a' v a t := by
  have hh := hub_min h
  obtain ⟨⟨i,hi⟩,b⟩ := a
  obtain ⟨⟨j,hj⟩,u⟩ := a'
  cases i <;> cases j <;> cases b <;> cases u <;>
    simp [Socket,taxi,spine,place,abs_eq_max_neg] at he ⊢ <;> omega

omit [NeZero s] [NeZero r] in
theorem root_near (h : Wide s r) (ht : 0 < t)
    (he : taxi zero (spine s r a t) ≤ 1) :
    a.1.1 ≠ Dir.y ∧ t = 1 := by
  have hh := hub_min h
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases i <;> cases b <;> simp [taxi,zero,spine,place,abs_eq_max_neg] at he ⊢ <;> omega

theorem root_dist (s r : ℕ) (a : Arm d) (h : a.1.1 ≠ Dir.y) :
    taxi zero (spine s r a 1) = 1 := by
  obtain ⟨⟨i,hi⟩,b⟩ := a
  cases i <;> cases b <;> simp [taxi,zero,spine,place] at h ⊢

end Atlas

end Exciton
