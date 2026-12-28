module

public import Exciton.ReefShare

/-! Gaussian control of the distance from the stationary point, weighted by the mass. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R) (h₀ : 0 < f 0) (hn : 128*(1+Real.pi*R) ≤ δ*M)
include hf h₀ hn

theorem share_drop (hx : |x| ≤ 1/4) :
    share f M R (height f x) ≤ 3/2 * bell (M/4) (x-hf.center) := by
  rw [share_shift f M R _ hf.bottom]
  refine mul_le_mul (by linarith only [(abs_le.mp (hf.share_bottom h₀ hn)).2,hf.small])
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  unfold bottom
  linarith only [hf.rise hx,mul_nonneg hf.positive.le (sq_nonneg (x-hf.center))]

omit hf h₀ hn in
theorem small_bell (hm : 0 < a) (y : ℝ) : bell a y ≤ 1 := by
  rw [bell,Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

theorem share_cap (hx : |x| ≤ 1/4) : share f M R (height f x) ≤ 3/2 :=
  (hf.share_drop h₀ hn hx).trans (mul_le_of_le_one_right (by norm_num)
    (small_bell (by have := hf.positive; positivity) _))

theorem share_far (hx : |x| ≤ 1/4) :
    share f M R (height f x)*|x-hf.center| ≤ 12/Real.sqrt M := by
  have hm := hf.positive
  refine (mul_le_mul_of_nonneg_right (hf.share_drop h₀ hn hx) (abs_nonneg _)).trans ?_
  rw [mul_assoc,mul_comm (bell ..)]
  apply (mul_le_mul_of_nonneg_left (bell_grad hm _) (by norm_num : (0:ℝ) ≤ 3/2)).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (small_bell (by positivity) _)) (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq (by ring)

end Shape

end Exciton.Glide
