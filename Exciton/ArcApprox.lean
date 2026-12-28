module

public import Exciton.ArcError

/-! Comparison with a positive main term on a common, untilted integration interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem stationary_arc (hg : Close f g M δ R) (hc : Differentiable ℂ g)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ‖arc g (Real.pi*R) 0 / f x - area M (Real.pi*R)‖ ≤
      2053*δ*area M (Real.pi*R) := by
  have hp := hf.positive
  refine (norm_sub_le_norm_sub_add_norm_sub _ (arc g (Real.pi*R) x / f x) _).trans ?_
  rw [← sub_div,norm_div,norm_sub_rev]
  have h₁ : ‖arc g (Real.pi*R) x - arc g (Real.pi*R) 0‖ / ‖f x‖ ≤ Real.exp (-M/12) := by
    refine (div_le_div_of_nonneg_right (hf.shift_small hg hc hx) (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        (hf.floor_simple hx)).trans ?_)
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hf.small]
  linarith [hf.arc_error hg hc.continuous hx ha, area_cost hp hf.arc_radius hf.accuracy hn]

theorem arc_positive (h₀ : 0 < (f 0).re) (hi : (f 0).im = 0) (hx : |x| ≤ 1/4) :
    0 < (f x).re ∧ (f x).im = 0 := by
  have he := (eq_div_iff hf.active).mp (hf.score_real hx)
  rw [← he,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hi,
    zero_mul,sub_zero,mul_zero,zero_mul,add_zero]
  exact ⟨mul_pos (hf.score_positive hx) h₀,rfl⟩

theorem arc_approx (h₀ : 0 < (f 0).re) (hi : (f 0).im = 0)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, Close f g M δ R → Differentiable ℂ g →
      ‖arc g (Real.pi*R) 0 - C‖ ≤ 2053*δ*C := by
  obtain ⟨x,hx,ha⟩ := hf.saddle
  obtain ⟨hr,hi⟩ := hf.arc_positive h₀ hi hx.le
  have he : ((f x).re:ℂ) = f x := Complex.ext rfl hi.symm
  have ht : ‖f x‖ = (f x).re := by
    conv_lhs => rw [← he,Complex.norm_real,Real.norm_of_nonneg hr.le]
  refine ⟨area M (Real.pi*R) * (f x).re, mul_pos (area_pos hf.positive hf.arc_radius) hr,
    fun g hg hc => ?_⟩
  have hh := mul_le_mul_of_nonneg_right (hf.stationary_arc hg hc hx.le ha hn) (norm_nonneg (f x))
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ (hf.real_ne hx.le),ht,mul_assoc] at hh
  rw [Complex.ofReal_mul,he]
  exact hh

end Shape

end Glide

end Exciton
