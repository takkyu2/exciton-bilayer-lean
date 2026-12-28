module

public import Exciton.GridSolo

/-! The exceptional singletons have the same parity. Every singleton contact lies inside a bulk patch. -/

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

omit [NeZero r] [NeZero s] in
theorem live_separate (hl : live d s p) (he : taxi p q ≤ 1) :
    ¬ extra s r q := by
  have hx := far_hub hl.1 r
  have hy := far_axis hl.2.1
  have hc := near_coords he
  simp only [abs_eq_max_neg] at hx hy hc
  rintro (⟨_,hh,_⟩|⟨hy',_⟩)
  · rw [abs_eq_max_neg] at hh; omega
  omega

theorem parity_axis (t : ℤ) : |t| % 2 = t % 2 := by
  rw [abs_eq_max_neg]
  omega

theorem parity_rad (p : Spot) : rad p % 2 = (p.x+p.z) % 2 := by
  have hx := parity_axis p.x
  have hz := parity_axis p.z
  unfold rad
  omega

theorem parity_taxi (p q : Spot) : taxi p q % 2 = (rad p + p.y - (rad q + q.y)) % 2 := by
  have hx := parity_axis (p.x-q.x)
  have hy := parity_axis (p.y-q.y)
  have hz := parity_axis (p.z-q.z)
  have hp := parity_rad p
  have hq := parity_rad q
  unfold taxi
  omega

omit [NeZero s] [NeZero r] in
theorem extra_parity (hp : extra s r p) : (rad p + p.y) % 2 = 1 := by
  rcases hp with ⟨hz,hx,hn⟩|⟨hy,hr⟩
  · have hc := notch_odd hn
    have he := end_eq s r
    rw [rad,hz,abs_zero,hx]
    omega
  have he := notch_odd hr.2
  omega

omit [NeZero s] [NeZero r] in
theorem extra_apart (hp : extra s r p) (hq : extra s r q) : taxi p q ≠ 1 := by
  have he := parity_taxi p q
  have ht := extra_parity hp
  have hv := extra_parity hq
  omega

omit [NeZero r] [NeZero s] in
theorem touching_solos (hp : solo d s r p) (hq : solo d s r q)
    (he : taxi p q = 1) : live d s p ∧ live d s q := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact ⟨hp,hq⟩
  · exact (live_separate hp he.le hq).elim
  · exact (live_separate hq ((taxi_comm _ _).trans he).le hp).elim
  exact (extra_apart hp hq he).elim

end Atlas

end Exciton
