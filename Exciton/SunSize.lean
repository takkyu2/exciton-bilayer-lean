module

public import Exciton.SunChoose

/-! Small correction and a large penalty for every nonzero shift when the coupling grows. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem Scale.large_d (q : Scale R h n d) : 512 ≤ d := q.large.1

theorem Scale.dpos (q : Scale R h n d) : 0 < d := by linarith only [q.large_d]

theorem Scale.d1 (q : Scale R h n d) : 1 ≤ d := by linarith only [q.large_d]

theorem Scale.cold (q : Scale R h n d) : h^2 + 2/(h*R) ≤ 5/d := by
  have hd := q.dpos
  have hh := q.mesh.step
  have hr := q.mesh.pos
  have he : h ≤ 1/d := by rw [le_div_iff₀ hd,mul_comm]; exact q.hi
  have hx : h ≤ 1 := he.trans (one_div_le_one_div_of_le (by norm_num) q.d1 |>.trans
    (by norm_num))
  have ht : 2/(h*R) ≤ 4/d := by
    rw [div_le_div_iff₀ (by positivity) hd,q.power]
    have hp : d^2 ≤ d^8 := pow_le_pow_right₀ q.d1 (by decide)
    linarith only [mul_le_mul_of_nonneg_right q.lo hd.le,mul_le_mul_of_nonneg_left hp hh.le]
  rw [show (5:ℝ)/d = 1/d + 4/d by ring]
  exact add_le_add ((show h^2 ≤ h by rw [sq]; exact mul_le_of_le_one_right hh.le hx).trans he) ht

theorem Scale.fine (q : Scale R h n d) : Fine R h n d (16*d^2) := by
  have hd := q.dpos
  have hh := q.mesh.step
  refine ⟨q.mesh,by linarith only [q.large_d],?_,?_,?_,?_,q.cold.trans ?_⟩
  · linarith only [q.hi,mul_le_mul_of_nonneg_right q.d1 hh.le]
  · exact q.cap.trans (q.large.2.2.trans (exp_le_exp.mpr (by linarith)))
  · linarith only [mul_le_mul_of_nonneg_right q.lo hd.le]
  · rw [q.power,div_le_iff₀ (by positivity)]
    have hp := pow_le_pow_left₀ (by norm_num) q.large_d 3
    have he := mul_le_mul_of_nonneg_right hp (show 0 ≤ d^4 by positivity)
    linarith only [he,mul_le_mul_of_nonneg_right q.lo (by positivity : 0 ≤ d^7),
      show 0 ≤ d^4 by positivity]
  rw [div_le_div_iff₀ hd (by norm_num)]
  linarith only [q.large_d]

theorem Scale.small (q : Scale R h n d) : toll R d n ≤ 1/d := by
  have hd := q.dpos
  have hL : 0 < period R := period_pos q.mesh.pos
  have ht : period R ≤ 8*d^8 := by
    rw [period,q.power]
    exact mul_le_mul_of_nonneg_right (by linarith only [pi_le_four]) (by positivity)
  have hn : (n:ℝ)+1 ≤ 10*d^9 := by linarith only [q.cap,one_le_pow₀ (n:=9) q.d1]
  have hh : 18+4*(period R)^2 ≤ 274*d^16 := by
    linarith only [pow_le_pow_left₀ hL.le ht 2,one_le_pow₀ (n:=16) q.d1]
  rw [le_div_iff₀ hd,toll,tax]
  have he : (n+1:ℝ)*(2*(exp (-d)*9*(18+4*period R^2)))*d ≤
      10*d^9*(2*(exp (-d)*9*(274*d^16)))*d := by gcongr
  refine he.trans ?_
  linarith only [q.large.2.1,show 0 ≤ d^26*exp (-d) by positivity]

theorem Scale.cost (q : Scale R h n d) : error R h d n ≤ 8/d := by
  have hd := q.dpos
  have ht : 1/d ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (by linarith only [q.large_d])
  have hu := pow_le_pow_left₀ (toll_nn ..) q.small 2
  rw [error,show (8:ℝ)/d=5/d+3*(1/d) by ring]
  linarith only [q.cold,q.small,hu,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 1/d)]

end Exciton.Solis
