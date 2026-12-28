module

public import Exciton.ReservoirMoments
public import Exciton.ReservoirProduct

/-! A cubic error bound for each independent reservoir transform against its Gaussian. -/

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

def gauss (s : ℝ) (z : ℂ) := Complex.exp (z^2*s/2)

theorem norm_arg (h : D.Bounded r) (t : ℝ) (z : ℂ) :
    ‖z^2 * D.variance t / 2‖ = ‖z‖^2 * D.variance t / 2 ∧
    ‖z^2 * D.variance t / 2‖ ≤ r^2 * ‖z‖^2 := by
  have hv := D.var_nonneg t
  have he : ‖z^2 * D.variance t / 2‖ = ‖z‖^2 * D.variance t / 2 := by
    simp [norm_pow,Complex.norm_real,Real.norm_of_nonneg hv]
  refine ⟨he,he.le.trans ?_⟩
  linarith [mul_le_mul_of_nonneg_left (D.var_bound t h) (sq_nonneg ‖z‖),
    mul_nonneg hv (sq_nonneg ‖z‖)]

theorem gaussian_cost (h : D.Bounded r) (hr : 0 ≤ r) (t : ℝ) (hz : ‖z‖*(2*r) ≤ 1) :
    ‖D.centeredExp t z - gauss (D.variance t) z‖ ≤
      3*‖z‖^3*r*D.variance t := by
  obtain ⟨he,hh⟩ := D.norm_arg h t z
  have hp : r^2 * ‖z‖^2 ≤ 1 := by nlinarith [pow_le_pow_left₀ (by positivity) hz 2]
  have hx := Complex.norm_exp_sub_one_sub_id_le (hh.trans hp)
  rw [he] at hx
  have hv := D.var_nonneg t
  have hm : ‖z‖ * D.variance t ≤ r := by
    apply le_trans (mul_le_mul_of_nonneg_left (D.var_bound t h) (norm_nonneg _))
    nlinarith
  have ht := D.cubic h t hz
  rw [gauss]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (1 + z^2*D.variance t/2) _)
  rw [← sub_sub,norm_sub_rev (1+_),← sub_sub]
  apply (add_le_add ht hx).trans
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ ‖z‖^3 * D.variance t by positivity),
    show 0 ≤ ‖z‖^3*r*D.variance t by positivity]

theorem tracks (h : D.Bounded r) (hr : 0 ≤ r) (t : ℝ) (hz : ‖z‖*(2*r) ≤ 1) :
    Tracks (D.centeredExp t z) (gauss (D.variance t) z) (r^2*‖z‖^2)
      (3*‖z‖^3*r*D.variance t) := by
  have hv := D.var_nonneg t
  refine ⟨(D.limit_complex h t z).trans ?_,(Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.mpr (D.norm_arg h t z).2), (D.gaussian_cost h hr t hz).trans ?_⟩
  · rw [Real.exp_le_exp,← sq_abs z.re]
    gcongr
    exact Complex.abs_re_le_norm _
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by positivity))

end Data

end Reservoir

end Exciton
