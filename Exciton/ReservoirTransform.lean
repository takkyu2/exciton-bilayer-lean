module

public import Exciton.ReservoirField

/-! Centered and raw number transforms at an arbitrary complex auxiliary field. -/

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

def field (t : ℝ) (z : ℂ) :=
  ∑ i, (D.weight t i:ℂ) * Complex.exp (z * D.point i)

def centeredExp (t : ℝ) (z : ℂ) :=
  ∑ i, (D.prob t i:ℂ) * Complex.exp (z * D.diff t i)

theorem field_zero (t : ℝ) : D.field t 0 = D.total t := by simp [field,total]

theorem centered_factor (t : ℝ) (z : ℂ) :
    D.centeredExp t z = Complex.exp (-z*D.mean t) * D.field t z / D.total t := by
  rw [field,Finset.mul_sum,Finset.sum_div,centeredExp]
  apply sum_congr rfl
  intro i _
  rw [diff,Complex.ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add,
    Data.prob,Complex.ofReal_div,neg_mul]
  ring

theorem centered_zero (t : ℝ) : D.centeredExp t 0 = 1 := by
  rw [centered_factor,field_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,
    div_self (by exact_mod_cast (D.total_pos t).ne')]

theorem centered_diff (t : ℝ) : Differentiable ℂ (D.centeredExp t) := by
  unfold centeredExp
  fun_prop

theorem field_shift (t u : ℝ) (z : ℂ) :
    D.field t (u+z) = D.field (t+u) z := by
  simp only [field,weight,exponent,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_mul]
  apply sum_congr rfl
  intro i _
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem norm_le (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z‖ ≤ ∑ i, D.prob t i * Real.exp (z.re * D.diff t i) := by
  refine (norm_sum_le ..).trans_eq (sum_congr rfl (fun i _ => ?_))
  simp [Complex.norm_real,Real.norm_of_nonneg (D.prob_pos t i).le,
    Complex.norm_exp,Complex.mul_re]

end Data

end Reservoir

end Exciton
