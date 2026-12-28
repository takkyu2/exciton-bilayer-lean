module

public import Exciton.NacreCost

/-! A nonzero denominator for each source arc separately. -/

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

theorem room (hn : 128*(1+Real.pi*R) ≤ δ*M) : 1 ≤ M :=
  mass_large hf.small hf.positive hf.arc_radius hn

theorem arc_min (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    area M (Real.pi*R)/2 ≤ ‖arc f (Real.pi*R) 0 / f hf.center‖ := by
  have ha := hf.stationary_arc hf.self hf.smooth hf.central hf.derivative_zero hn
  have hb := area_pos hf.positive hf.arc_radius
  have hh := norm_sub_norm_le (area M (Real.pi*R):ℂ) (arc f (Real.pi*R) 0 / f hf.center)
  rw [norm_sub_rev,Complex.norm_real,Real.norm_of_nonneg hb.le] at hh
  nlinarith [hf.small]

theorem arc_ne (hn : 128*(1+Real.pi*R) ≤ δ*M) : arc f (Real.pi*R) 0 ≠ 0 := by
  intro he
  have ha := hf.arc_min hn
  rw [he,zero_div,norm_zero] at ha
  linarith [area_pos hf.positive hf.arc_radius]

theorem arc_reduce (hn : 128*(1+Real.pi*R) ≤ δ*M) (hb : 0 ≤ b)
    (hg : ‖arc g (Real.pi*R) 0 / f hf.center‖ ≤ b*area M (Real.pi*R)) :
    ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0‖ ≤ 2*b := by
  rw [← div_div_div_cancel_right₀ (hf.real_ne hf.central) (arc g _ _) (arc f _ _),
    norm_div,div_le_iff₀ (norm_pos_iff.mpr
      (div_ne_zero (hf.arc_ne hn) (hf.real_ne hf.central)))]
  linarith [mul_le_mul_of_nonneg_left (hf.arc_min hn) hb]

end Shape


end Glide

end Exciton
