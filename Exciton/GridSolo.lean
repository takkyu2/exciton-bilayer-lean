module

public import Exciton.GridFence

/-! The singletons left by the two exceptional matchings and by the bulk patches. -/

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

def belt (s r : ℕ) (p : Spot) := band s r p ∨
  (p.z = 0 ∧ hub s r - 4 ≤ |p.x| ∧ |p.x| < hub s r)

def extra (s r : ℕ) (p : Spot) :=
  (p.z = 0 ∧ |p.x| = hub s r + 4 ∧ notch s r p.y) ∨ (p.y = 4 ∧ regular s r p)

def solo (d : Bool) (s r : ℕ) (p : Spot) := live d s p ∨ extra s r p

def vacant (d : Bool) (s r : ℕ) (p : Spot) :=
  Fits d s r p ∧ ¬ shade s r p ∧ ¬ solo d s r p

theorem belt_iff (s r : ℕ) (p : Spot) :
    belt s r p ↔ p.z = 0 ∧ |p.x| ≠ hub s r ∧ abs (|p.x|-hub s r) ≤ 4 := by
  unfold belt band
  simp only [abs_eq_max_neg]
  omega

theorem near_coords (he : taxi p q ≤ 1) :
    |p.x-q.x| ≤ 1 ∧ |p.y-q.y| ≤ 1 ∧ |p.z-q.z| ≤ 1 ∧
    |rad p - rad q| ≤ 1 ∧ abs (|p.x| - |q.x|) ≤ 1 := by
  simp only [taxi,rad,abs_eq_max_neg] at he ⊢
  omega

omit [NeZero r] in
theorem regular_limits (h : Wide s r) (hr : regular s r p) :
    15 ≤ rad p ∧ rad p ≤ reach s r - 17 ∧
      (rad p ≤ hub s r - 17 ∨ hub s r + 15 ≤ rad p) :=
  ⟨(notch_limits h hr.2).1,(notch_limits h hr.2).2,notch_far h hr.2⟩

omit [NeZero r] in
theorem axis_free (h : Wide s r) (hr : regular s r p) :
    |p.x| ≤ hub s r - 17 ∨ hub s r + 15 ≤ |p.x| := by
  have he := (regular_limits h hr).2.2
  have hh := hub_min h
  rcases hr.1 with hx|hz
  · left; rw [hx,abs_zero]; omega
  simpa [rad,hz] using he

omit [NeZero r] in
theorem solo_clear (h : Wide s r) (hp : Fits d s r p) (hs : solo d s r p) :
    |p.x| ≤ reach s r - 2 ∧ 4 ≤ p.y ∧ p.y ≤ reach s r - 2 ∧ |p.z| ≤ reach s r - 2 ∧
    (|p.x| ≤ hub s r - 4 ∨ hub s r + 4 ≤ |p.x|) := by
  have hh := hub_min h
  rcases hs with hh'|⟨hz,hx,hn⟩|⟨hy,hr⟩
  · have ht := far_end hh'.1 hp.1
    have hf := far_hub hh'.1 r
    have hu := far_axis hh'.2.1
    have hy := hp.2.1
    have he := far_end hh'.2.1 (show |p.y| ≤ reach s r by rw [abs_of_nonneg hy]; exact hp.2.2.1)
    rw [abs_of_nonneg hy] at hu he
    have hz : |p.z| ≤ reach s r - 2 := by
      cases d
      · rw [hp.2.2.2.2 rfl,abs_zero,reach]; omega
      have hx := far_end (hh'.2.2 rfl) hp.2.2.2.1
      omega
    omega
  · have he := notch_limits h hn
    rw [hz,abs_zero]
    unfold reach at *
    omega
  have he := (regular_limits h hr).2.1
  have hx := axis_free h hr
  have hc := abs_nonneg p.x
  have hd := abs_nonneg p.z
  unfold rad reach at he
  unfold reach
  omega

omit [NeZero r] in
theorem solo_buffer (h : Wide s r) (hp : Fits d s r p) (hs : solo d s r p)
    (he : taxi p q ≤ 1) : ¬shade s r q := by
  have ht := solo_clear h hp hs
  have hc := near_coords he
  simp only [abs_eq_max_neg] at hc ht
  rintro (⟨hy,_⟩|⟨_,hx⟩|⟨hy,_⟩|⟨_,hx,_⟩) <;> (try simp only [abs_eq_max_neg] at *) <;> omega

end Atlas

end Exciton
