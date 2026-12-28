module

public import Exciton.Bridges

/-! A calculus inequality for a nonnegative cost f whose initial slope measures a distinguished insertion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

variable {β r U a b : ℝ} {f g : ℝ → ℝ}

def factor (r a b : ℝ) := 1 + a^2/r + (a^2)^2 + b^2

theorem factor_pos (hr : 0 < r) (a b : ℝ) : 0 < factor r a b := by
  unfold factor
  positivity

theorem slope_charge (hr : 0 < r) (hb : r ≤ β) (hu : 0 < U)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ f t)
    (hd : ∀ t, HasDerivAt f (-(β*U)*g t) t)
    (hg : ∀ t, DifferentiableAt ℝ g t)
    (hg₀ : 0 ≤ g 0) (hg₁ : g 0 ≤ a^2)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, |deriv g t| ≤ β * (b*b+a^2*a^2)/2) :
    g 0 ^ 2 ≤ 2 * factor r a b / U * f 0 := by
  have hβ := hr.trans_le hb
  let D := factor r a b
  have hD : 0 < D := factor_pos hr _ _
  rcases hg₀.eq_or_lt with h|h
  · rw [← h,zero_pow (by decide)]
    exact mul_nonneg (by positivity) (hf _ (Set.left_mem_Icc.mpr zero_le_one))
  let t := g 0 / (β*D)
  have ht : 0 < t := by unfold t; positivity
  have h₁ : t ≤ 1 := by
    rw [show t = g 0 / (β*D) from rfl, div_le_iff₀ (by positivity),one_mul]
    have hs : a^2/r ≤ D := by unfold D factor; nlinarith [sq_nonneg (a^2),sq_nonneg b]
    apply hg₁.trans
    rw [mul_comm]
    exact (div_le_iff₀ hr).mp hs |>.trans (mul_le_mul_of_nonneg_left hb hD.le)
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun t => -(β*U)*g t) ht
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have he₁ : f t - f 0 = -(β*U)*g c*t := by
    rw [sub_zero] at he
    exact ((eq_div_iff ht.ne').mp he).symm
  have he₂ : β*D*t = g 0 := mul_div_cancel₀ _ (by positivity)
  have hn : g 0 / 2 ≤ g c := by
    have hu' := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hg x) (fun x hx => hl x hx)
      (Set.left_mem_Icc.mpr zero_le_one)
      (show c ∈ Set.Icc (0:ℝ) 1 from ⟨hc.1.le,hc.2.le.trans h₁⟩)
    rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hc.1] at hu'
    have hh : b*b+a^2*a^2 ≤ D := by
      unfold D factor
      linarith [show 0 ≤ a^2/r by positivity]
    have hk := mul_le_mul (mul_le_mul_of_nonneg_left hh hβ.le) hc.2.le hc.1.le
      (mul_pos hβ hD).le
    linarith [(abs_le.mp hu').1]
  have hx : β*U*(g 0 / 2)*t ≤ f 0 := by
    have hl' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn
      (mul_pos hβ hu).le) ht.le
    linarith [hf _ ⟨ht.le,h₁⟩]
  rw [div_mul_eq_mul_div,le_div_iff₀ hu]
  calc
    _ = 2 * D * (β*U*(g 0/2)*t) := by
      linear_combination -U * g 0 * he₂
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)



end Spread

end Exciton
