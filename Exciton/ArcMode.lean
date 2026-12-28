module

public import Exciton.ArcTogether
public import Exciton.Integrate

/-! Integrate integer characters on a rescaled interval, with any common bias. -/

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

theorem arc_sum {J : Type} [Fintype J] (F : J → ℂ → ℂ) (hc : ∀ j, Continuous (F j)) (b x : ℝ) :
    arc (fun z => ∑ j, F j z) b x = ∑ j, arc (F j) b x := by
  exact intervalIntegral.integral_finsetSum (f:=fun j (y : ℝ) => F j (x+y*Complex.I))
    (fun j _ => ((hc j).comp (by fun_prop)).intervalIntegrable ..)

theorem arc_scale (f : ℂ → ℂ) (c : ℂ) (b x : ℝ) :
    arc (fun z => c*f z) b x = c*arc f b x :=
  intervalIntegral.integral_const_mul _ _

theorem arc_price (f : ℂ → ℂ) (c : ℂ) (b x : ℝ) :
    arc (fun z => f z / c) b x = arc f b x / c :=
  intervalIntegral.integral_div _ _

def breadth (R : ℝ) := R * Cold.turn

theorem breadth_positive (hR : 1 ≤ R) : 0 < breadth R :=
  mul_pos (lt_of_lt_of_le zero_lt_one hR) Cold.turn_pos

theorem arc_mode (hR : 1 ≤ R) (c : ℂ) (k m : ℕ) :
    arc (fun z => Complex.exp ((c+z/R)*((k:ℂ)-m))) (Real.pi*R) 0 =
      if k=m then (breadth R:ℂ) else 0 := by
  have hr : R ≠ 0 := by linarith
  have he : (fun y : ℝ => Complex.exp ((c+((0:ℝ)+y*Complex.I)/R)*((k:ℂ)-m))) =
      fun y => Complex.exp (c*((k:ℂ)-m)) *
        Complex.exp ((((k:ℤ)-m:ℤ):ℂ)*Complex.I*(↑(y/R):ℂ)) := by
    funext y
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [arc,he,intervalIntegral.integral_const_mul]
  have hh := intervalIntegral.integral_comp_div (a:=-(Real.pi*R)) (b:=Real.pi*R)
    (fun y => Complex.exp ((((k:ℤ)-m:ℤ):ℂ)*Complex.I*(y:ℝ))) hr
  rw [neg_div,mul_div_cancel_right₀ _ hr,Cold.angle_integral,Complex.real_smul] at hh
  rw [hh]
  by_cases h : k=m
  · subst k; simp [breadth]
  simp [sub_eq_zero,h]

end Glide

end Exciton
