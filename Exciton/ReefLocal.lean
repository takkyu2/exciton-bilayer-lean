module

public import Exciton.CrestAngle
public import Exciton.TrailLift

/-! A first difference of a lifted local term is summable over all its possible centers. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]

namespace Trails
open Spread Knots
variable {ε : ℝ} {W : (Point N → ℝ) → ℝ} {i : Point N} {k : ℕ}

theorem transfer_osc (he : 0 ≤ ε) (hw : SmallPiece distance i k ε W)
    (A : Edge N → ℝ) (e : Edge N) (u : ℝ) :
    |transfer W i k (A+Pi.single e u) - transfer W i k A| ≤ 4 * budget ε i k e e * |u| := by
  rw [transfer,chart_add,transfer]
  refine (hw.flat.osc (by positivity) (by positivity) hw.small _ _).trans
    ((mul_le_mul_of_nonneg_left (chart_sum i k e u) (by positivity)).trans ?_)
  have ht : (1/16:ℝ)^k * rise k ^ 3 ≤ 8*(1/2:ℝ)^k := by
    have hh := one_le_pow₀ (show 1 ≤ rise k from one_le_pow₀ (by norm_num)) (n:=3)
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [hh] : rise k ^ 3 ≤ (rise k ^ 3)^2)
       (by positivity)).trans (radius_price k)
  have hf : fall i e.1 ^ 2 ≤ fall e.1 i := by
    rw [fall_rev]
    nlinarith [fall_le e.1 i,fall_nn e.1 i]
  have hv : volume ι ≤ volume ι ^ 2 := by
    unfold volume
    nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n:=Fintype.card ι)]
  have hg := mul_le_mul (mul_le_mul ht hf (sq_nonneg _) (by positivity)) hv (volume_nn _)
    (mul_nonneg (by positivity) (fall_nn _ _))
  unfold budget
  rw [show fall e.1 e.1 = 1 by simp [fall,distance_same]]
  convert mul_le_mul_of_nonneg_right hg (show 0 ≤ 4*ε*|u| by positivity) using 1 <;> ring

end Trails

end Torus


end Exciton
