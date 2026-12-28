module

public import Mathlib

/-! Weighted estimates on graphs of response maps with a test displacement. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

def Fits (W B : E →ₗ[ℝ] E) (d : ℝ) :=
  ∀ p, d^2 * ‖W (B p)‖^2 ≤ ‖W p‖^2

def Graph (W B : E →ₗ[ℝ] E) (A : E → E) (z : E) (d c : ℝ) :=
  ∀ y, ‖W (A y)‖^2 ≤ d^2 * (‖W (y + B (A y) - z)‖^2 + c^2)

def Expense (W : E →ₗ[ℝ] E) (A : E → E) (z : E) (d c : ℝ) :=
  Graph W 0 A z d c

theorem Graph.mono (h : Graph W B A z d c) (hd : 0 ≤ d) (hv : d ≤ v) :
    Graph W B A z v c := fun y =>
  (h y).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hv _) (by positivity))

theorem Graph.zero (W B : E →ₗ[ℝ] E) (z : E) (d c : ℝ) :
    Graph W B (fun _ => 0) z d c := by
  intro y
  rw [map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem Expense.iff : Expense W A z d c ↔
    ∀ y, ‖W (A y)‖^2 ≤ d^2 * (‖W (y-z)‖^2 + c^2) := by
  simp only [Expense,Graph,LinearMap.zero_apply,add_zero]

theorem Expense.base (h : Expense W A 0 d 0) (hd : 0 ≤ d) (y : E) :
    ‖W (A y)‖ ≤ d * ‖W y‖ := by
  have hx := Expense.iff.mp h y
  rw [sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,← mul_pow] at hx
  exact le_of_sq_le_sq hx (by positivity)

theorem Expense.at_test (h : Expense W A z d c) (hd : 0 ≤ d) (hc : 0 ≤ c) :
    ‖W (A z)‖ ≤ d*c := by
  have hx := Expense.iff.mp h z
  rw [sub_self,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add,← mul_pow] at hx
  exact le_of_sq_le_sq hx (by positivity)

theorem Graph.schur (h : Graph W (B+C) A z d c)
    (hf : ∀ y, F y = A (y-C (F y))) : Graph W B F z d c := by
  intro y
  have hx := h (y-C (F y))
  rw [← hf y,LinearMap.add_apply,show y-C (F y)+(B (F y)+C (F y)) =
    y+B (F y) by abel] at hx
  exact hx

theorem Graph.scale (h : Graph W (L.comp (B.comp M)) A (L z) d c)
    (hl : ∀ y, ‖W (L y)‖ ≤ ‖W y‖) (hm : ∀ y, ‖W (M y)‖ ≤ ‖W y‖) :
    Graph W B (fun y => M (A (L y))) z d c := by
  intro y
  refine (pow_le_pow_left₀ (norm_nonneg _) (hm _) 2).trans ((h (L y)).trans ?_)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← map_add,← map_sub]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hl _) 2) _) (sq_nonneg _)

end Exciton.Glaze
