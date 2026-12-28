module

public import Exciton.ArcShift

/-! Integrate the local saddle estimate without presuming periodicity in the second angle. -/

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

theorem arc_error (hg : Close f g M δ R) (hc : Continuous g)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    ‖arc g (Real.pi*R) x / f x - area M (Real.pi*R)‖ ≤
      2052*δ*area M (Real.pi*R) + (4*(Real.pi*R))*Real.exp (-M/12) := by
  have hp := hf.positive
  have hd := hf.accuracy
  have hr := hf.arc_radius
  let b := Real.pi*R
  let P (y : ℝ) := g (x+y*Complex.I)/f x - (bell M y:ℂ)
  have he (y : ℝ) (hy : |y| ≤ b) :
      ‖P y‖ ≤ 1026*δ*bell (M/4) y + 2*Real.exp (-M/12) := by
    rcases le_total |y| 1 with h|h
    · exact (hf.main_part hg hx ha h).trans (le_add_of_nonneg_right (by positivity))
    exact (hf.other_part hg hx h hy).trans
      (le_add_of_nonneg_left (by have := bell_pos (M/4) y; positivity))
  have hb : 1 ≤ b := hr
  have hq : Continuous (fun y : ℝ => g (x+y*Complex.I)/f x) := by fun_prop
  have hs : Continuous (fun y : ℝ => (bell M y:ℂ)) := Complex.continuous_ofReal.comp (bell_smooth M)
  have hi : Continuous (fun y => 1026*δ*bell (M/4) y) :=
    continuous_const.mul (bell_smooth _)
  have ht : (∫ y in -b..b, P y) = arc g b x / f x - area M b := by
    rw [arc,area,← intervalIntegral.integral_div,← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_sub (hq.intervalIntegrable ..) (hs.intervalIntegrable ..)]
  change ‖arc g b x / f x - area M b‖ ≤ 2052*δ*area M b + (4*b)*Real.exp (-M/12)
  rw [← ht]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Eventually.of_forall (fun y h => he y (abs_le.mpr ⟨h.1.le,h.2⟩)))
    ((hi.add continuous_const).intervalIntegrable ..)).trans ?_
  rw [intervalIntegral.integral_add (hi.intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
  change 1026*δ*area (M/4) b + _ ≤ _
  linarith [mul_le_mul_of_nonneg_left (area_wide M hb) hd.le]

end Shape

end Glide

end Exciton
