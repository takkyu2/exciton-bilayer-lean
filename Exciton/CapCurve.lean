module

public import Exciton.HighSide

/-! Uniform response bound, even as the hopping decreases to zero. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus

open Weak Expansion

variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] {w : Bond P N → ℝ}
    {m n K : ℕ} {U β h ε : ℝ}

theorem HighSide.curve (hL : ∀ i, 3 ≤ P i * N i)
    (hm : m ≤ Fintype.card (Box P N)) (hc : Crossing P N w h)
    (hh : 0 ≤ h) (he : h ≤ ε) (hb : 0 < β) (hu : β*h^2 ≤ ε)
    (hw : HighSide P N w m U β h) (hn : ∀ i, n ≤ N i)
    {r s : ι → ℝ} (hr : ∀ i, |r i| ≤ 1) (hs : ∀ i, |s i| ≤ 1) :
    |stiffness w m U β r s| ≤
      Fintype.card (Box P N) * responseBound (incidenceBound P) n (face P N).card (capped P ε) := by
  rcases hw with ha|ha
  · refine (box_stiffness hL hm U hc hh hb ha hn hr hs).trans ?_
    have hu' := he.trans (cap_ge P (hh.trans he))
    have hr' : 0 < radius (2*incidenceBound P) := by linarith [radius_gt (2*incidenceBound P)]
    unfold responseBound
    gcongr
  rw [stiffness_scaled w hm,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans ?_ (cap_response P n _ hb he hu)
  exact ha.response (proper hL w) hm hb (internal w) (incident w)
    (twist (scaled_le hr)) (twist (scaled_le hs)) (exact_seam w hn _) (exact_seam w hn _)
    hh hc

end Torus

end Exciton
