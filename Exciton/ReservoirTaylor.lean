module

public import Exciton.ReservoirStrip

/-! Explicit second- and third-order remainders for scalar complex exponentials. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

theorem remove_linear (z : ℂ) :
    ‖Complex.exp z - 1 - z‖ ≤ 3*Real.exp ‖z‖*‖z‖^2 := by
  have he := Real.one_le_exp_iff.mpr (norm_nonneg z)
  rcases le_total ‖z‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (le_mul_of_one_le_left
      (sq_nonneg _) (by linarith))
  apply (norm_sub_le ..).trans
  apply (add_le_add_left (norm_sub_le ..) _).trans
  rw [norm_one]
  have hh := Real.add_one_le_exp ‖z‖
  nlinarith [Complex.norm_exp_le_exp_norm z,mul_le_mul_of_nonneg_left
    (show 1 ≤ ‖z‖^2 by nlinarith) (Real.exp_pos ‖z‖).le]

theorem remove_square (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1 - z - z^2/2‖ ≤ ‖z‖^3 := by
  have hh := Complex.exp_bound hz (show 0 < 3 by decide)
  rw [show Complex.exp z - 1 - z - z^2/2 = Complex.exp z - (1+z+z^2/2) by ring]
  norm_num [sum_range_succ,Nat.factorial] at hh
  linarith [pow_nonneg (norm_nonneg z) 3]

namespace Data
variable (D : Data)

theorem second (t : ℝ) (z : ℂ) :
    D.centeredExp t z - 1 =
      ∑ i, (D.prob t i:ℂ) * (Complex.exp (z * D.diff t i) - 1 - z * D.diff t i) := by
  simp only [mul_sub,mul_one,sum_sub_distrib,centeredExp]
  have hh : ∑ i, (D.prob t i:ℂ)*(z * D.diff t i) = 0 := by
    simp only [mul_left_comm _ z,← Finset.mul_sum,← Complex.ofReal_mul,← Complex.ofReal_sum,
      D.centered,Complex.ofReal_zero,mul_zero]
  rw [hh,sub_zero,← Complex.ofReal_sum,D.sum_prob,Complex.ofReal_one]

theorem third (t : ℝ) (z : ℂ) :
    D.centeredExp t z - 1 - z^2*D.variance t / 2 =
      ∑ i, (D.prob t i:ℂ) *
        (Complex.exp (z * D.diff t i) - 1 - z * D.diff t i - (z * D.diff t i)^2 / 2) := by
  rw [D.second,variance,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_div,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

end Data

end Reservoir

end Exciton
