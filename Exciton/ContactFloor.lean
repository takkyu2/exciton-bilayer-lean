module

public import Exciton.SpinPositive

/-! A physical exciton correlation bounded away from zero at a fixed exchange temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {V : Major X Y} {δ β b t θ : ℝ} {r : ℕ}

theorem mark_floor {z p w : ℂ} {a t : ℝ} (hz : 0 < z)
    (he : ‖z*w-p‖ ≤ a * |t|) (ht : |t| ≤ p.re / 2 / (1+|a|)) :
    p.re / 2 / z.re ≤ w.re := by
  have ha : a * |t| ≤ p.re / 2 :=
    (mul_le_mul_of_nonneg_right (show a ≤ 1+|a| by linarith [le_abs_self a])
      (abs_nonneg _)).trans (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp ht)
  have hd := (neg_le_abs (z*w-p).re).trans ((Complex.abs_re_le_norm _).trans (he.trans ha))
  have hz' := Complex.pos_iff.mp hz
  rw [Complex.sub_re,Complex.mul_re,← hz'.2,zero_mul,sub_zero] at hd
  rw [div_le_iff₀ hz'.1]
  linarith

theorem contact_floor (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card < L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card < O'.card)
    (hc : Aligned L O' C δ) (hn : C ≠ 0) (hb : 0 < b)
    (hl : Lᶜ.card + O'ᶜ.card < r) (hr : r < L.card + O'.card) (x : X) (y : Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t β : ℝ, |t| ≤ ε → 0 < β → β*t^2 = b →
      ε ≤ (G (joinedNet g f C t) r U β 0 (.inl x) (.inr y)).re := by
  obtain ⟨hz,hp⟩ := spun_positive h hs hx k ks hy hc hn hb hl hr x y
  have hw := radius_pos h hs hx.le k ks hy.le C (phase 0)
  have hz' := (Complex.pos_iff.mp hz).1
  have hp' := (Complex.pos_iff.mp hp).1
  let a := markLoss (marker r x y) * localSlope h k L O' C (phase 0) b
  let p := (spinNum h k hx hy C δ b r x y).re / 2
  have hpp : 0 < p := half_pos hp'
  refine ⟨min (p/(spinZ h k L O' C δ 0 b r).re)
    (min (localRadius h k L O' C (phase 0)) (p / (1+|a|))),by positivity,?_⟩
  intro t β ht hβ he
  rw [le_min_iff,le_min_iff] at ht
  refine (min_le_left ..).trans (mark_floor hz (a:=a) ?_ ht.2.2)
  simpa only [a,mul_assoc] using num_error h hs hx k ks hy hc ht.2.1 hβ hb he (within hr) x y


end Virtual

end Exciton
