module

public import Exciton.Small

/-! Every disjoint cut that forces a zero buys an independent Schwarz factor. All edges in the same cut are varied together. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {E X : Type} {s : Finset ℕ} {a : E → ℕ} {f : (E → ℂ) → ℂ}
    {l : E → ℂ} {c : ℝ}

def Limited (l : E → ℂ) : Prop := ∀ e, ‖l e‖ ≤ 4
def vary (a : E → ℕ) (i : ℕ) (l : E → ℂ) (z : ℂ) (e : E) : ℂ :=
  if a e = i then z else l e

theorem vary_diff (a : E → ℕ) (i : ℕ) (l : E → ℂ) (e : E) :
    Differentiable ℂ fun z => vary a i l z e := by
  by_cases hi : a e = i
  · simp [vary,hi]
  simp [vary,hi]

theorem Limited.vary_ok (hl : Limited l) (a : E → ℕ) (i : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 4) :
    Limited (vary a i l z) := by
  intro e
  unfold vary
  split
  · exact hz
  exact hl e

theorem limited_one : Limited (1 : E → ℂ) := by intro e; simp

theorem one_disk {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 4))
    (h : ∀ z : ℂ, ‖z‖ < 4 → ‖g z‖ ≤ c) (hz : g 0 = 0) : ‖g 1‖ ≤ c / 4 := by
  have hm : Set.MapsTo g (Metric.ball 0 4) (Metric.closedBall (g 0) c) := by
    intro z ht
    rw [Metric.mem_ball,dist_zero_right] at ht
    rw [Metric.mem_closedBall,hz,dist_zero_right]
    exact h _ ht
  simpa [hz] using Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm
    (show (1:ℂ) ∈ Metric.ball 0 4 by simp)

def Regular (f : (E → ℂ) → ℂ) := ∀ m : ℂ → E → ℂ,
  (∀ e, Differentiable ℂ fun z => m z e) → (∀ z, ‖z‖ ≤ 4 → Limited (m z)) →
    DifferentiableOn ℂ (fun z => f (m z)) (Metric.ball 0 4)

theorem cuts_aux (hr : Regular f) (hf : ∀ l, Limited l → ‖f l‖ ≤ c)
    (hz : ∀ i ∈ s, ∀ l, Limited l → (∀ e, a e = i → l e = 0) → f l = 0)
    (hl : Limited l) (ho : ∀ e, a e ∈ s → l e = 1) :
    ‖f l‖ ≤ c / 4^s.card := by
  induction s using Finset.induction_on generalizing l with
  | empty => simpa using hf l hl
  | @insert i s hi ih =>
    have he : vary a i l 1 = l := by
      funext e
      unfold vary
      split
      · next h => exact (ho _ (by rw [h]; simp)).symm
      rfl
    rw [← he,card_insert_of_notMem hi,pow_succ,← div_div]
    refine one_disk (g := fun z => f (vary a i l z))
      (hr _ (vary_diff a i l) (fun _ => hl.vary_ok a i)) ?_ ?_
    · intro z hz'
      apply ih (fun j hj => hz j (mem_insert_of_mem hj)) (hl.vary_ok a i hz'.le)
      intro e he
      have hne : a e ≠ i := fun h => hi (h ▸ he)
      exact (ite_eq_right hne).trans (ho e (mem_insert_of_mem he))
    exact hz i (mem_insert_self ..) _ (hl.vary_ok a i (by simp)) fun e h => ite_eq_left h

theorem cuts {n : ℕ} (hr : Regular f) (hf : ∀ l, Limited l → ‖f l‖ ≤ c)
    (hz : ∀ i < n, ∀ l, Limited l → (∀ e, a e = i → l e = 0) → f l = 0) :
    ‖f 1‖ ≤ c / 4^n := by
  simpa only [card_range] using cuts_aux (a := a) (s := range n) hr hf
    (fun i hi => hz i (mem_range.mp hi)) limited_one (fun _ _ => rfl)

end Exciton.Cold
