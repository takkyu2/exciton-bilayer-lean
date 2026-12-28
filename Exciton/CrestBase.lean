module

public import Exciton.CrestSlope
public import Exciton.Vault

/-! Convexity of the unperturbed lifted value from the Gaussian band. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {F G : ℂ → ℝ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem central_cont :
    ContinuousOn (fun x : ℝ => height f x) Knots.zone := by
  apply ContinuousOn.log
  · exact (hf.smooth.continuous.comp Complex.continuous_ofReal).norm.continuousOn
  exact fun x hx => norm_ne_zero_iff.mpr (hf.real_ne (Knots.in_zone.mp hx))

omit hf in
theorem height_gauss (M x : ℝ) : height (gauss M) x = M*x^2/4 := by
  have he : (M:ℂ)*(x:ℂ)^2/4 = Complex.ofReal (M*x^2/4) := by simp
  unfold height gauss
  rw [he,Complex.norm_exp,Complex.ofReal_re,Real.log_exp]

theorem central_curve (hx : |x| ≤ 1/4) (hu : |u| ≤ 1) :
    M*(7/16)*u^2 ≤ height f (↑(x+u)) + height f (↑(x-u)) - 2*height f x := by
  have ht := hf.level_disk.curve (fun _ hz => hf.level_le hz)
    (mul_pos hf.accuracy hf.positive) hx hu
  simp only [level,height_gauss] at ht
  have hh := mul_nonneg hf.positive.le (sq_nonneg u)
  linarith [(abs_le.mp ht).1,mul_le_mul_of_nonneg_right hf.small hh]

end Shape


end Glide

end Exciton
