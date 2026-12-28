module

public import Exciton.NacreIntegral

/-! The single insertion on a charge arc agrees with its value at the saddle to inverse square-root accuracy. -/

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

theorem estimate_arc (hg : Close f g M δ R) (hc : Differentiable ℂ g)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0 - g hf.center/f hf.center‖ ≤
      640*δ/Real.sqrt M := by
  have hp := hf.positive
  have hd := hf.accuracy
  have hg' := (hf.guard hg hc).sub (hf.guard hf.self hf.smooth) (hf.norm_center hg hf.central)
  have hh := hf.guarded hg' hn (show 0 ≤ 32*δ/Real.sqrt M by positivity)
    (fun y hy => hf.first_small hg hc hf.central hf.derivative_zero hy)
  rw [arc_remainder hc hf.smooth,sub_div,mul_div_cancel_right₀ _ (hf.arc_ne hn)] at hh
  have hs : Real.sqrt M ≤ M := (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith [hf.room hn]⟩)
  have ht := div_le_div_of_nonneg_left hd.le (Real.sqrt_pos.mpr hp) hs
  refine hh.trans ?_
  simp only [div_eq_mul_inv] at ht ⊢
  linarith

omit hf in
theorem bell_sq (hM : 0 < M) (y : ℝ) :
    y^2*bell (M/4) y ≤ 32/M*bell (M/4/4) y := by
  have hh : M*y^2 ≤ 32*Real.exp (3*M*y^2/64) := by
    linarith [Real.add_one_le_exp (3*M*y^2/64),mul_nonneg hM.le (sq_nonneg y)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hM,bell,bell,
    show -(M/4/4*y^2/4) = -(M/4*y^2/4) + 3*M*y^2/64 by ring,Real.exp_add]
  convert mul_le_mul_of_nonneg_left hh
    (Real.exp_pos (-(M/4*y^2/4))).le using 1 <;> ring

end Shape


end Glide

end Exciton
