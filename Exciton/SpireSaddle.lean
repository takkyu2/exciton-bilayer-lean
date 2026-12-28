module

public import Exciton.SpireDisc
public import Exciton.SpireWalk

/-! Cost of using a common stationary point before and after an angular increment. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {E : Type} [AddCommGroup E] {F : E → ℂ → ℂ} {v : E} {D : ℝ}

theorem angle_gap (hf : ∀ t, Shape (F t) M δ R) (hD : 0 ≤ D)
    (ho : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
      |height (F (t+v)) z + height (F (t-v)) z - 2*height (F t) z| ≤ D)
    (t : E) (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) :
    |(height (F (t+v)) y - height (F t) y) -
      (height (F (t+v)) x - height (F t) x)| ≤ 8*δ*M*(y-x)^2 + 8*D := by
  by_cases he : y = x
  · subst y; simp; positivity
  have ha := abs_pos.mpr (sub_ne_zero.mpr he)
  have hh : |y-x| ≤ 1 := by linarith [abs_sub y x]
  have hp := (hf t).positive
  have hm := (hf t).accuracy
  let c := (2*(δ*M)*|y-x|^2 + 2*D) / |y-x|
  have hc : 0 < c := by unfold c; positivity
  have hb (z : ℂ) (hz : ‖z‖ ≤ 2) : |height (F (t+v)) z - height (F t) z| ≤ c := by
    refine (le_div_iff₀ ha).mpr ?_
    have h₂ (s : E) : |level M (F (s+v)) z+level M (F (s-v)) z-2*level M (F s) z| ≤ D := by
      unfold level
      convert ho z hz s using 2
      ring
    have hr := increment_scaled ha.le hh (mul_pos hm hp).le hD
      (fun s => (hf s).level_le hz) h₂ t
    rw [level,level,sub_sub_sub_cancel_right,mul_comm |y-x|] at hr
    exact hr
  refine (variation (hf t) (hf (t+v)) hx hy hc hb).trans_eq ?_
  unfold c
  rw [mul_assoc,div_mul_cancel₀ _ ha.ne',sq_abs]
  ring

def Shape.bottom (hf : Shape f M δ R) := height f hf.center

theorem saddle_loss (hf : ∀ t, Shape (F t) M δ R) (hD : 0 ≤ D)
    (ho : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
      |height (F (t+v)) z + height (F (t-v)) z - 2*height (F t) z| ≤ D)
    (t : E) :
    height (F (t+v)) (hf t).center - 8*D ≤ (hf (t+v)).bottom := by
  let y := (hf (t+v)).center
  let x := (hf t).center
  have hl := (abs_le.mp (angle_gap hf hD ho t (hf t).central (hf (t+v)).central)).1
  have hr := (hf t).rise (hf (t+v)).central
  have hm := mul_nonneg (hf t).positive.le (sq_nonneg (y-x))
  have ht := mul_le_mul_of_nonneg_right (hf t).small hm
  dsimp only [x,y] at hm ht
  unfold Shape.bottom
  linarith

end Glide

end Exciton
