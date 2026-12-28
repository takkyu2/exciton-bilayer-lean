module

public import Exciton.EchoCost

/-! Keep multiplicative estimates for complex ratios without choosing branches of the logarithm. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

open Filter Topology
variable {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

theorem fade_le (k : ℕ) : fade k ≤ 2 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem denominator {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) (hs : r ≤ 1/2) :
    1/2 ≤ ‖1+a‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (-a)
  rw [sub_neg_eq_add,norm_one,norm_neg] at hh
  linarith

theorem divide_near {a b : ℂ} {s r : ℝ} (ha : ‖a-b‖ ≤ s) (hb : ‖b‖ ≤ r)
    (hs : r ≤ 1/2) : ‖(1+a)/(1+b)-1‖ ≤ 2*s := by
  have hp := denominator hb hs
  have hu : 0 < ‖1+b‖ := by linarith
  rw [div_sub_one (norm_pos_iff.mp hu),add_sub_add_left_eq_sub,norm_div,div_le_iff₀ hu]
  nlinarith [mul_le_mul_of_nonneg_left hp ((norm_nonneg _).trans ha)]

theorem tracked {a b : ℂ} {s : ℝ} {n : ℕ}
    (ha : ‖a-1‖ ≤ 2*s) (hb : ‖b-1‖ ≤ 4*n*s) (ht : 4*(n:ℝ)*s ≤ 1) :
    ‖a*b-1‖ ≤ 4*((n:ℝ)+1)*s := by
  have hh : ‖b‖ ≤ 2 := by
    have := norm_le_norm_sub_add b 1
    rw [norm_one] at this
    linarith
  rw [show a*b-1 = (a-1)*b+(b-1) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  linarith [mul_le_mul ha hh (norm_nonneg _) ((norm_nonneg _).trans ha)]

theorem compare_near {a b : ℂ} {s : ℝ} (ha : ‖a-1‖ ≤ s)
    (hb : ‖b-1‖ ≤ s) (hs : s ≤ 1/2) : ‖a/b-1‖ ≤ 4*s := by
  have he : ‖(a-1)-(b-1)‖ ≤ s+s := (norm_sub_le ..).trans (add_le_add ha hb)
  simpa only [add_sub_cancel,two_mul,show 1+(a-1) = a by ring,show 1+(b-1) = b by ring,
    show 4*s = (s+s)+(s+s) by ring] using divide_near he hb hs

end Knots

end Exciton
