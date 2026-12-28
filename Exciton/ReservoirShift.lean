module

public import Exciton.ReservoirDecay

/-! Real parts retune the distribution exactly. Imaginary parts run over a full period. -/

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

theorem norm_factor (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z‖ = Real.exp (-z.re * D.mean t) * ‖D.field t z‖ / D.total t := by
  rw [D.centered_factor,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (D.total_pos t).le,Complex.norm_exp]
  simp [Complex.mul_re]

theorem shift_norm (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z‖ = Real.exp (D.work t z.re) *
      ‖D.centeredExp (t+z.re) (z.im*Complex.I)‖ := by
  have he := D.field_shift t z.re (z.im*Complex.I)
  rw [Complex.re_add_im] at he
  rw [D.norm_factor t,D.norm_factor (t+z.re),he,work,Real.exp_sub,Real.exp_sub,
    Real.exp_log (D.total_pos _),Real.exp_log (D.total_pos _),neg_mul,Real.exp_neg]
  simp only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_mul,Real.exp_zero,one_mul]
  have h₁ := D.total_pos t
  have h₂ := D.total_pos (t+z.re)
  field_simp

theorem principal (t u : ℝ) : ‖D.centeredExp t (u*Complex.I)‖ ≤ 1 := by
  have he := D.norm_le t (u*Complex.I)
  simpa only [Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_mul,Real.exp_zero,mul_one,D.sum_prob] using he

theorem limit_complex (h : D.Bounded r) (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z‖ ≤ Real.exp (r^2 * z.re^2) := by
  rw [D.shift_norm]
  apply le_trans (mul_le_of_le_one_right (Real.exp_pos _).le (D.principal ..))
  exact Real.exp_le_exp.mpr (D.work_bound h ..)

theorem suppression (h : D.Bounded r) (ha : 0 ≤ a) (he : D.Adjacent (t+z.re) a)
    (hu : |z.im| ≤ Real.pi) :
    ‖D.centeredExp t z‖ ≤ Real.exp (r^2*z.re^2 - a^2*z.im^2/16) := by
  rw [D.shift_norm,sub_eq_add_neg,Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (D.work_bound h ..)) (D.drops he ha hu)
    (norm_nonneg _) (Real.exp_pos _).le

end Data

end Reservoir

end Exciton
