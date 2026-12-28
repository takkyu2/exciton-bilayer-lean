module

public import Exciton.GlazeGraph

/-! A scalar gauge of the translated right side and its dependence on the output. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

def gauge (W : E →ₗ[ℝ] E) (x : E) (c : ℝ) := Real.sqrt (‖W x‖^2+c^2)

theorem gauge_nn (W : E →ₗ[ℝ] E) (x : E) (c : ℝ) :
    0 ≤ gauge W x c := Real.sqrt_nonneg _

theorem gauge_sq (W : E →ₗ[ℝ] E) (x : E) (c : ℝ) :
    gauge W x c ^2 = ‖W x‖^2+c^2 := Real.sq_sqrt (by positivity)

theorem gauge_left (W : E →ₗ[ℝ] E) (x : E) (c : ℝ) :
    ‖W x‖ ≤ gauge W x c :=
  le_of_sq_le_sq (by rw [gauge_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) (gauge_nn ..)

theorem gauge_right (W : E →ₗ[ℝ] E) (x : E) (c : ℝ) :
    c ≤ gauge W x c :=
  le_of_sq_le_sq (by rw [gauge_sq]; exact le_add_of_nonneg_left (sq_nonneg _)) (gauge_nn ..)

theorem gauge_lip (W : E →ₗ[ℝ] E) (x y : E) (c : ℝ) :
    gauge W x c ≤ gauge W y c + ‖W (x-y)‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (gauge_nn ..) (norm_nonneg _))
  rw [add_sq,gauge_sq,gauge_sq]
  have h : ‖W x‖ ≤ ‖W y‖ + ‖W (x-y)‖ :=
    calc
      _ = ‖W y+W (x-y)‖ := by rw [← map_add,add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [hh,mul_le_mul_of_nonneg_right (gauge_left W y c) (norm_nonneg (W (x-y)))]

theorem graph_iff (hd : 0 ≤ d) : Graph W B A z d c ↔
    ∀ y, ‖W (A y)‖ ≤ d*gauge W (y+B (A y)-z) c := by
  constructor
  · intro h y
    refine le_of_sq_le_sq ?_ (mul_nonneg hd (gauge_nn ..))
    rw [mul_pow,gauge_sq]
    exact h y
  intro h y
  have hh := pow_le_pow_left₀ (norm_nonneg _) (h y) 2
  rwa [mul_pow,gauge_sq] at hh

theorem expense_iff (hd : 0 ≤ d) : Expense W A z d c ↔
    ∀ y, ‖W (A y)‖ ≤ d*gauge W (y-z) c := by
  simp only [Expense,graph_iff hd,LinearMap.zero_apply,add_zero]

theorem fits_iff (hd : 0 ≤ d) :
    Fits W B d ↔ ∀ q, d*‖W (B q)‖ ≤ ‖W q‖ := by
  constructor
  · intro h q
    exact le_of_sq_le_sq (by rw [mul_pow]; exact h q) (norm_nonneg _)
  intro h q
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (h q) _

end Exciton.Glaze
