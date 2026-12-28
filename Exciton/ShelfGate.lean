module

public import Exciton.ShelfOrbit
public import Exciton.CrestOrder

/-! Decompose log modulus by adding vertices, with locality uniform in the preceding set. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Exciton.Knots
set_option backward.isDefEq.respectTransparency false

open Expansion Census
variable {I V : Type} [DecidableEq I]

variable {W W' : Finset I → ℂ} {G : I → Finset I} {ε : ℝ} {D k : ℕ}
    {i : I} {J : Finset I} {R : ℕ → I → Prop}

def costAt (W : Finset I → ℂ) (i : I) (J : Finset I) :=
  Real.log ‖sumAt W (insert i J)‖ - Real.log ‖sumAt W J‖

theorem Local.cost_log (h : Local G W D ε) (i : I) (J : Finset I) :
    costAt W i J = Real.log ‖gate W {i} J‖ := by
  rw [gate,singleton_union,norm_div,Real.log_div (norm_ne_zero_iff.mpr (h.never _))
    (norm_ne_zero_iff.mpr (h.never _)),costAt]

theorem Local.cost_le (h : Local G W D ε) (i : I) (J : Finset I) :
    |costAt W i J| ≤ 1 := by
  by_cases hi : i ∈ J
  · simp [costAt,hi]
  rw [h.cost_log]
  have ht : ‖gate W {i} J-1‖ ≤ 1/2 := by
    rw [gate,singleton_union]
    exact (h.quotient hi).trans (by linarith [h.small])
  exact (log_near (h.gate_ne _ _) ht).trans (by linarith)

theorem Local.cost_compare (h : Local G W D ε) (h' : Local G W' D ε)
    (he : ε*2^D ≤ 1/256) (hR : Buffer G R) (hw : alike W W' R) (ht : R k i) (J : Finset I) :
    |costAt W i J - costAt W' i J| ≤ fade k := by
  by_cases hi : i ∈ J
  · simpa [costAt,hi] using fade_nonneg k
  have hp := h.nonneg
  have hf := fade_nonneg k
  have ha := h.gates h' he hR hw (disjoint_singleton_left.mpr hi)
    (by simpa using ht : ∀ j ∈ ({i}:Finset I), R k j) (by simp)
  rw [card_singleton,Nat.cast_one] at ha
  have hb : ‖gate W {i} J / gate W' {i} J - 1‖ ≤ fade k / 2 :=
    ha.trans (by nlinarith)
  rw [h.cost_log,h'.cost_log,← Real.log_div (norm_ne_zero_iff.mpr (h.gate_ne _ _))
    (norm_ne_zero_iff.mpr (h'.gate_ne _ _)),← norm_div]
  apply (log_near (div_ne_zero (h.gate_ne _ _) (h'.gate_ne _ _)) ?_).trans (by linarith)
  exact ha.trans (by nlinarith [fade_le k])

theorem Local.log_sum [Fintype I] (h : Local G W D ε) :
    ∑ i, costAt W i (pre I i) = Real.log ‖sumAt W univ‖ := by
  have hh := Classical.choose_spec (restore_order (univ : Finset I))
    (fun J => Real.log ‖sumAt W J‖)
  have he : sumAt W ∅ = 1 := by simp [sumAt,subtotal,h.empty]
  simp only [he,norm_one,Real.log_one,sub_zero] at hh
  unfold costAt pre
  exact hh

end Exciton.Knots
