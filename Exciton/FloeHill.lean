module

public import Exciton.FloeChord

/-! Pay the cost of using a common saddle by two positive source displacements. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

def slack : ℝ := 1/100000000000

def stride : ℝ := 1/1000000000000

theorem stride_pos : 0 < stride := by norm_num [stride]

theorem secant_square (hm : 0 < M) (ht : 0 < t) (hd : 0 < y) (hl : 0 < L)
    (hg : M/16*y^2 ≤ L) (hc : L*t ≤ a*y)
    (hh : (1/2-slack)*M*t^2 ≤ a+b) :
    M*t^2*L ≤ 32*(exp a + exp b - (2+(1/2-slack)*M*t^2)) := by
  have ha : 0 < a := pos_of_mul_pos_left ((mul_pos hl ht).trans_le hc) hd.le
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hl ht).le hc 2) hm.le
  have hf := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  have hj : M*t^2*L ≤ 16*a^2 := by
    apply le_of_mul_le_mul_right _ hl
    linarith only [he,hf]
  linarith only [hj,hh,quadratic_le_exp_of_nonneg ha.le,add_one_le_exp b]

theorem Bowl.cost (h : Bowl H M) (hm : 0 < M) (ht : 0 < t)
    (hy : |y| ≤ 1/4) (hp : |x+t| ≤ 1/4) (hn : |x-t| ≤ 1/4)
    (hg : M/16*(x-y)^2 ≤ H x - H y)
    (hh : (1/2-slack)*M*t^2 ≤ H (x+t) + H (x-t) - 2*H x) :
    M*t^2*(1-exp (H y-H x)) ≤
      32*(exp (H (x+t)-H x) + exp (H (x-t)-H x) - (2+(1/2-slack)*M*t^2)) := by
  have hu : 1-exp (H y-H x) ≤ H x-H y := by linarith only [add_one_le_exp (H y-H x)]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ M*t^2)).trans ?_
  have hd := (show 0 ≤ M/16*(x-y)^2 by positivity).trans hg
  rcases hd.eq_or_lt with he|he
  · linarith only [congrArg (M*t^2 * ·) he,hh,add_one_le_exp (H (x+t)-H x),
      add_one_le_exp (H (x-t)-H x)]
  rcases lt_or_gt_of_ne (show y ≠ x from by rintro rfl; simp at he) with hx|hx
  · exact secant_square hm ht (sub_pos.mpr hx) he hg
      (by linarith only [h.chord hm hy hp hx (by linarith : x < x+t)]) (by linarith only [hh])
  rw [add_comm (exp _)]
  exact secant_square hm ht (sub_pos.mpr hx) he (by rw [← neg_sub x y,neg_sq]; exact hg)
    (by linarith only [h.chord hm hn hy (by linarith : x-t < x) hx]) (by linarith only [hh])

end Saddle

end Exciton.Boreas.Vortex
