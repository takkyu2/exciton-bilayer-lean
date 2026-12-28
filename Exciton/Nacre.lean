module

public import Exciton.SpireMass

/-! Control of a perturbed numerator near the stationary point using its own analytic ratio. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

omit hf in
theorem disk_shift (hx : |x| ≤ 1/4) (hz : ‖z‖ ≤ 1) : ‖(x:ℂ)+z‖ ≤ 2 := by
  refine (norm_add_le ..).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith

omit hf in
theorem imag_size (y : ℝ) : ‖(y:ℂ)*Complex.I‖ = |y| := by
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]

theorem ratio_lip (hg : Close f g M δ R) (hc : Differentiable ℂ g) (hx : |x| ≤ 1/4)
    (hz : ‖z‖ ≤ 1) : ‖g (x+z)/f (x+z)-g x/f x‖ ≤ 2*δ*‖z‖ := by
  let H (v : ℂ) := g (x+v)/f (x+v)
  have hh : MapsTo H (ball (0:ℂ) (3/2)) (closedBall (H 0) (2*δ)) := by
    intro v hv
    have ha : ‖(x:ℂ)+v‖ ≤ 2 := by
      apply (norm_add_le ..).trans
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith [mem_ball_zero_iff.mp hv]
    rw [mem_closedBall,dist_eq_norm]
    unfold H
    rw [add_zero]
    refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
    rw [norm_sub_rev (1:ℂ),two_mul]
    exact add_le_add (hg.center _ ha)
      (hg.center x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith))
  have hs : Differentiable ℂ (fun v : ℂ => (x:ℂ)+v) := by fun_prop
  have hd : DifferentiableOn ℂ H (ball 0 (3/2)) := by
    refine (hc.comp hs).differentiableOn.div (hf.smooth.comp hs).differentiableOn ?_
    intro v hv
    apply hf.nonzero
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [mem_ball_zero_iff.mp hv]
  have ha := Complex.norm_dslope_le_div_of_mapsTo_ball hd hh
    (mem_ball_zero_iff.mpr (show ‖z‖ < 3/2 by linarith))
  have he := sub_smul_dslope H 0 z
  rw [sub_zero,smul_eq_mul] at he
  have ht : H 0 = g x/f x := by simp [H]
  rw [← ht,show g (x+z)/f (x+z) = H z from rfl,← he,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [hf.accuracy]) (norm_nonneg _)

end Shape


end Glide

end Exciton
