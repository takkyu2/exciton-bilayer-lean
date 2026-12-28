module

public import Exciton.ReservoirTaylor

/-! Non-asymptotic errors proportional to the true variance of the block. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

namespace Data
variable (D : Data)

theorem quadratic (h : D.Bounded r) (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z - 1‖ ≤ 3*Real.exp (‖z‖*(2*r))*‖z‖^2*D.variance t := by
  rw [D.second,variance,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  have hp := D.prob_pos t i
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply le_trans (mul_le_mul_of_nonneg_left (remove_linear _) hp.le)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  apply le_trans _ (le_of_eq (show D.prob t i * (3*Real.exp (‖z‖*(2*r))*
    (‖z‖^2 * (D.diff t i)^2)) = _ by ring))
  gcongr
  exact D.diff_bound t h i

theorem cubic (h : D.Bounded r) (t : ℝ) (hz : ‖z‖*(2*r) ≤ 1) :
    ‖D.centeredExp t z - 1 - z^2*D.variance t / 2‖ ≤
      ‖z‖^3*(2*r)*D.variance t := by
  rw [D.third,variance,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro i _
  have hp := D.prob_pos t i
  have he := D.diff_bound t h i
  have hh : ‖z*(D.diff t i:ℂ)‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans hz
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp.le]
  apply le_trans (mul_le_mul_of_nonneg_left (remove_square hh) hp.le)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,pow_succ |D.diff t i| 2,sq_abs]
  linarith [mul_le_mul_of_nonneg_left he
    (show 0 ≤ D.prob t i * ‖z‖^3 * (D.diff t i)^2 by positivity)]

end Data

end Reservoir

end Exciton
