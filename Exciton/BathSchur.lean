module

public import Mathlib

/-! A weighted finite matrix estimate for the inverse of the resampling generator. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] {C A : I → I → ℝ} {w r a b : I → ℝ} {d u v : ℝ}


def energy (w r : I → ℝ) := ∑ i, (w i * r i)^2

structure Small (C : I → I → ℝ) (w : I → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  pay : ∀ r : I → ℝ, (∀ i, 0 ≤ r i) →
    (∑ i, w i * r i * (w i * ∑ j, C i j * r j)) ≤ energy w r / 2

structure RowCol (A : I → I → ℝ) (d : ℝ) : Prop where
  nn : ∀ i j, 0 ≤ A i j
  row : ∀ i, ∑ j, A i j ≤ d
  col : ∀ j, ∑ i, A i j ≤ d

theorem RowCol.form (h : RowCol A d) (r : I → ℝ) :
    (∑ i, ∑ j, A i j * (r i * r j)) ≤ d * ∑ i, r i ^ 2 := by
  have hr (i : I) : ∑ j, A i j * r i ^ 2 ≤ d * r i ^ 2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _) (sq_nonneg _)
  have hc (j : I) : ∑ i, A i j * r j ^ 2 ≤ d * r j ^ 2 := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.col _) (sq_nonneg _)
  have hb : (∑ i, ∑ j, A i j * (r i * r j)) ≤
      ∑ i, ∑ j, (A i j * r i^2 + A i j * r j^2)/2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_nonneg (h.nn i j) (sq_nonneg (r i - r j))]
  simp only [← sum_div,sum_add_distrib] at hb
  rw [sum_comm (f:=fun i j => A i j * r j^2)] at hb
  rw [mul_sum]
  linarith only [hb,sum_le_sum (s:=univ) (fun i _ => hr i),
    sum_le_sum (s:=univ) (fun i _ => hc i)]

theorem RowCol.small (h : RowCol A (1/2)) (hw : ∀ i, 0 < w i)
    (hc : ∀ i j, w i * C i j ≤ A i j * w j) : Small C w := by
  refine ⟨hw,fun r hr => ?_⟩
  have h₀ := h.form (fun i => w i * r i)
  unfold energy
  rw [div_mul_eq_mul_div,one_mul] at h₀
  refine le_trans ?_ h₀
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hi := mul_nonneg (hw i).le (hr i)
  convert mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc i j) (hr j)) hi using 1 <;> ring

theorem Small.solve (h : Small C w) (hr : ∀ i, 0 ≤ r i)
    (hh : ∀ i, r i ≤ a i + ∑ j, C i j * r j) :
    energy w r ≤ 4 * energy w a := by
  have hp := h.pay r hr
  have ht (i : I) : 3*(w i*r i)^2 ≤ 4*(w i*a i)^2 +
      4*(w i*r i * (w i * ∑ j, C i j * r j)) := by
    have hx := h.pos i
    have hy := hr i
    linarith only [mul_le_mul_of_nonneg_left (hh i) (by positivity : 0 ≤ w i ^ 2 * r i),
      sq_nonneg (w i * r i - 2*(w i*a i))]
  have hs := sum_le_sum (s:=univ) fun i _ => ht i
  simp only [sum_add_distrib,← mul_sum] at hs
  unfold energy at *
  linarith only [hp,hs]

end Exciton.Bath
