module

public import Exciton.GridPaint

/-! Even length intervals of singletons, shielded at the ends and preserved by the ordinary vertical matching. -/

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

variable {l l' : ℤ}

def stride (s : ℕ) (l : ℤ) := 2*(s:ℤ)*l
def window (s : ℕ) (l t : ℤ) := stride s l + 9 ≤ t ∧ t ≤ stride s (l+1) - 8
def inner (s : ℕ) (t : ℤ) := ∃ l, window s l t

theorem step (s : ℕ) (l : ℤ) : stride s (l+1) = stride s l + 2*s := by
  simp [stride,mul_add]

theorem always_even (s : ℕ) (l : ℤ) : stride s l % 2 = 0 := by
  rw [stride,mul_assoc]
  omega

theorem grows (s : ℕ) : Monotone (stride s) := by
  intro i j hi
  exact mul_le_mul_of_nonneg_left hi (by positivity)

omit [NeZero s] in
theorem spacing (h : inner s t) (l : ℤ) : t ≤ stride s l - 8 ∨ stride s l + 9 ≤ t := by
  obtain ⟨k,hk,he⟩ := h
  rcases lt_or_ge k l with hl|hl
  · exact .inl (by have := grows s (show k+1 ≤ l by omega); omega)
  exact .inr (by have := grows s hl; omega)

omit [NeZero s] in
theorem one_box (ht : window s l t) (hv : window s l' v) (hd : |t-v| ≤ 1) :
    l=l' := by
  rw [abs_eq_max_neg] at hd
  unfold window at ht hv
  rcases lt_trichotomy l l' with hl|hl|hl
  · have := grows s (show l+1 ≤ l' by omega)
    omega
  · exact hl
  have := grows s (show l'+1 ≤ l by omega)
  omega

def jump (t : ℤ) := if t%2 = 1 then t+1 else t-1

@[simp] theorem jump_twice (t : ℤ) : jump (jump t) = t := by
  unfold jump
  split_ifs <;> omega

theorem jump_dist (t : ℤ) : |t-jump t| = 1 := by
  rw [jump,abs_eq_max_neg]
  split <;> omega

omit [NeZero s] in
theorem jump_window (ht : window s l t) : window s l (jump t) := by
  have h₁ := always_even s l
  have h₂ := always_even s (l+1)
  unfold window at ht ⊢
  unfold jump
  split <;> omega

omit [NeZero s] in
@[simp] theorem jump_inner : inner s (jump t) ↔ inner s t := by
  have ee : ∀ u, inner s u → inner s (jump u) := by
    rintro u ⟨l,hl⟩
    exact ⟨l,jump_window hl⟩
  exact ⟨fun h => by simpa using ee _ h,ee _⟩

end Atlas

end Exciton
