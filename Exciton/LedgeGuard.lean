module

public import Exciton.LedgeRatio

/-! Retain the actual exponentially small tail through the contour comparison. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem guarded_small (hg : Guard f g M R c) (hn : 128*(1+Real.pi*R) ≤ δ*M)
    (htail : (4*(Real.pi*R)+1)*Real.exp (-M/12) ≤ u*area M (Real.pi*R)) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hi : ∀ y : ℝ, |y| ≤ 1 →
      ‖g (hf.center+y*Complex.I) / f hf.center‖ ≤ a*bell (M/4/4) y) :
    ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0‖ ≤ 2*(4*a+c*(u)) := by
  have hc := hg.nonneg
  have hs := hg.smooth.continuous
  let b := Real.pi*R
  let x := hf.center
  have hb : 1 ≤ b := hf.arc_radius
  have hx : |x| ≤ 1/4 := hf.central
  have ht (y : ℝ) (hy : |y| ≤ b) :
      ‖g (x+y*Complex.I)/f x‖ ≤ a*bell (M/4/4) y + c*Real.exp (-M/12) := by
    rcases le_total |y| 1 with h|h
    · exact (hi y h).trans (le_add_of_nonneg_right (by positivity))
    exact (hg.outer _ _ hx h hy).trans (le_add_of_nonneg_left
      (mul_nonneg ha (bell_pos ..).le))
  refine hf.arc_reduce hn (by positivity : 0 ≤ 4*a+c*(u)) ?_
  change ‖arc g b 0 / f x‖ ≤ _ * area M b
  apply (norm_le_norm_sub_add _ (arc g b x / f x)).trans
  rw [norm_sub_rev,← sub_div]
  apply le_trans (add_le_add (hg.margin x hx) (le_refl _))
  have hd' : Continuous (fun y => a*bell (M/4/4) y) := continuous_const.mul (bell_smooth _)
  have hh : ‖arc g b x / f x‖ ≤ a*area (M/4/4) b + (b - -b)*(c*Real.exp (-M/12)) := by
    rw [arc,← intervalIntegral.integral_div]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall (fun y h => ht y (abs_le.mpr ⟨h.1.le,h.2⟩)))
      ((hd'.add continuous_const).intervalIntegrable ..)).trans_eq ?_
    rw [intervalIntegral.integral_add (hd'.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    rfl
  have hr := mul_le_mul_of_nonneg_left htail hc
  linarith [mul_le_mul_of_nonneg_left (wide_twice M hb) ha,
    show 0 ≤ b*(c*Real.exp (-M/12)) from mul_nonneg (by linarith) (by positivity)]

end Shape



end Exciton.Glide
