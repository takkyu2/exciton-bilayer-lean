module

public import Exciton.ShelfBalance

/-! Additive logarithmic estimates for one background, including its product limit. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Exciton.Knots
set_option backward.isDefEq.respectTransparency false

open Expansion Census
variable {I V : Type} [DecidableEq I]

variable {W W' : Finset I → ℂ} {G : I → Finset I} {ε : ℝ} {D k : ℕ}
    {i : I} {J : Finset I} {R : ℕ → I → Prop}

variable [Fintype I] {Y Y' Z Z' : ℕ → Finset I → ℂ} {a b u v c : ℂ}

theorem Stable.costs (h : Stable G Y D ε (a/c)) (hc : c ≠ 0) :
    Tendsto (fun n => ∑ i, costAt (Y n) i (pre I i)) atTop (𝓝 (Real.log ‖a‖-Real.log ‖c‖)) := by
  have ha := (div_ne_zero_iff.mp h.live).1
  rw [← Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hc),← norm_div]
  exact (h.lim.norm.log (norm_ne_zero_iff.mpr h.live)).congr' (h.loc.mono (fun n hn => hn.log_sum.symm))

theorem near_logs (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : ‖(b/a)/(v/u)-1‖ ≤ fade k / 4) :
    |Real.log ‖b‖-Real.log ‖a‖-(Real.log ‖v‖-Real.log ‖u‖)| ≤ fade k := by
  rw [← Real.log_div (norm_ne_zero_iff.mpr hb) (norm_ne_zero_iff.mpr ha),
    ← Real.log_div (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hu),← norm_div,← norm_div,
    ← Real.log_div (norm_ne_zero_iff.mpr (div_ne_zero hb ha)) (norm_ne_zero_iff.mpr (div_ne_zero hv hu)),
    ← norm_div]
  have h := log_near (div_ne_zero (div_ne_zero hb ha) (div_ne_zero hv hu)) (by linarith [fade_le k] :
    ‖(b/a)/(v/u)-1‖ ≤ 1/2)
  linarith [fade_nonneg k]

theorem Stable.cross_log (h : Stable G Y D ε (a/c)) (h' : Stable G Y' D ε (b/c))
    (g : Stable G Z D ε (u/c)) (g' : Stable G Z' D ε (v/c))
    (he : ε*2^D ≤ 1/1000) (hR : Buffer G R) (ht : ∀ i ∈ J, R k i) (hc : J.card ≤ 10)
    (hw : ∀ n, alike (Y n) (Z n) R) (hw' : ∀ n, alike (Y' n) (Z' n) R)
    (hl : ∀ n S, Disjoint J S → Y n S = Y' n S)
    (hl' : ∀ n S, Disjoint J S → Z n S = Z' n S) :
    |Real.log ‖b‖-Real.log ‖a‖-(Real.log ‖v‖-Real.log ‖u‖)| ≤ fade k := by
  obtain ⟨ha,hc₀⟩ := div_ne_zero_iff.mp h.live
  have hd := h.cross h' g g' (by linarith) hR ht hc hw hw' hl hl'
  rw [div_div_div_cancel_right₀ hc₀,div_div_div_cancel_right₀ hc₀] at hd
  exact near_logs ha (div_ne_zero_iff.mp h'.live).1 (div_ne_zero_iff.mp g.live).1
    (div_ne_zero_iff.mp g'.live).1 (hd.trans (by nlinarith [fade_nonneg k]))

end Exciton.Knots
