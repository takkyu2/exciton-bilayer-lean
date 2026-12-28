module

public import Exciton.ArcArea

/-! A contour with two open ends can be shifted separately for each charge-difference angle. -/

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

def arc (f : ℂ → ℂ) (b x : ℝ) :=
  ∫ y in -b..b, f (x+y*Complex.I)

def ledge (f : ℂ → ℂ) (x b : ℝ) :=
  ∫ u in (0:ℝ)..x, f (u+b*Complex.I)

theorem contour (hf : Differentiable ℂ f) (x b : ℝ) :
    Complex.I * (arc f b x - arc f b 0) = ledge f x b - ledge f x (-b) := by
  have he := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (⟨0,-b⟩:ℂ) (⟨x,b⟩:ℂ) hf.differentiableOn
  change ledge f x (-b) - ledge f x b + Complex.I * arc f b x - Complex.I * arc f b 0 = 0 at he
  rw [mul_sub]
  linear_combination he

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem arc_radius : 1 ≤ Real.pi * R := by
  have hp := Real.pi_gt_three
  nlinarith [hf.radius]

theorem ledge_small (hg : Close f g M δ R) (hx : |x| ≤ 1/4) (hb : |b| = Real.pi*R) :
    ‖ledge g x b‖ ≤ Real.exp (-M/10)*|x| := by
  have he : ∀ y ∈ Set.uIoc 0 x, ‖g (y + b * Complex.I)‖ ≤ Real.exp (-M/10) := by
    intro y hy
    have hh : |y| ≤ 1/4 := by
      rw [Set.uIoc,Set.mem_Ioc] at hy
      rw [abs_le] at hx ⊢
      exact ⟨(le_min (by norm_num) hx.1).trans hy.1.le,hy.2.trans (max_le (by norm_num) hx.2)⟩
    exact hg.far _ (by simpa using hh) (by simpa [hb] using hf.arc_radius) (by simp [hb])
  simpa only [ledge,sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun y : ℝ => g (y + b * Complex.I)) he

theorem shift_small (hg : Close f g M δ R) (hs : Differentiable ℂ g) (hx : |x| ≤ 1/4) :
    ‖arc g (Real.pi*R) x - arc g (Real.pi*R) 0‖ ≤ Real.exp (-M/10) := by
  have hb := hf.arc_radius
  have hr : |Real.pi*R| = Real.pi*R := abs_of_nonneg (by linarith)
  rw [← one_mul ‖_‖,← Complex.norm_I,← norm_mul,contour hs]
  refine (norm_sub_le ..).trans ?_
  linarith [hf.ledge_small hg hx hr,hf.ledge_small hg hx ((abs_neg _).trans hr),
    mul_le_mul_of_nonneg_left hx (Real.exp_pos (-M/10)).le,Real.exp_pos (-M/10)]

end Shape

end Glide

end Exciton
