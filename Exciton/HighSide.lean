module

public import Exciton.FlexibleDecay
public import Exciton.FlexibleResponse
public import Exciton.Decay

/-! Joint bounds from either direct small hopping or exchange-scale canonical stability. -/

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

def HighSide (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    (w : Bond P N → ℝ) (m : ℕ) (U β h : ℝ) :=
  allowed P β h ∨ Flexible (grid w) (face P N) m U β
    (radius (2*incidenceBound P)) (cost (2*incidenceBound P))

theorem HighSide.cluster (hL : ∀ i, 3 ≤ P i * N i)
    (hm : m ≤ Fintype.card (Box P N)) (hc : Crossing P N w h)
    (hw : HighSide P N w m U β h) (x y : Box P N) :
    ‖G (grid w) m U β 0 x y‖ ≤ 27 / 2 ^ distance (cell P N x) (cell P N y) := by
  rcases hw with ha|ha
  · exact (box_cluster hL hm U 0 hc ha x y).trans
      (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  exact ha.cluster (proper hL w) hm (internal w) (incident w) (distance_lip w (cell P N x))
    (distance_same _)

def capped (P : ι → ℕ) (ε : ℝ) := ε + radius (2*incidenceBound P) * 12 * ε

omit [DecidableEq ι] [∀ i, NeZero (P i)] in
theorem cap_ge (P : ι → ℕ) (he : 0 ≤ ε) : ε ≤ capped P ε := by
  have hr := radius_gt (2*incidenceBound P)
  unfold capped
  exact le_add_of_nonneg_right (mul_nonneg (by linarith) he)

omit [DecidableEq ι] [∀ i, NeZero (P i)] in
theorem cap_response (P : ι → ℕ) (n k : ℕ) (hb : 0 < β) (hh : h ≤ ε) (he : β*h^2 ≤ ε) :
    responseBound (incidenceBound P) n k h * (1+gain (incidenceBound P) β h) ≤
      responseBound (incidenceBound P) n k (capped P ε) := by
  let d := incidenceBound P
  have hr : 0 < radius (2*d) := by linarith [radius_gt (2*d)]
  have hc : h * (1+gain d β h) ≤ capped P ε := by
    rw [gain,abs_of_pos hb,capped]
    calc
      _ = h + radius (2*d) * 12 * (β*h^2) := by ring
      _ ≤ _ := add_le_add hh (mul_le_mul_of_nonneg_left he (by positivity))
  have hi : responseBound d n k h * (1+gain d β h) =
      responseBound d n k (h*(1+gain d β h)) := by unfold responseBound; ring
  rw [hi]
  unfold responseBound d at *
  gcongr

end Torus

end Exciton
