module

public import Exciton.GlazeGauge
public import Exciton.GlazeConvex

/-! Changes to the response spend only an additive amount in the graph estimate. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

theorem Fits.reduce (h : Fits W B v) (hd : 0 ≤ d) (hv : d ≤ v) :
    Fits W B d := fun p =>
  (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hv _) (sq_nonneg _)).trans (h p)

theorem allowance {a x y q : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (he : x ≤ q+a) (hf : (d+4*u)*a ≤ y) (hg : y ≤ d*q+2*(u*x)) :
    y ≤ (d+4*u)*q := by
  rcases le_or_gt a q with h|h
  · have hh := mul_le_mul_of_nonneg_left (he.trans (add_le_add_right h q)) hu
    linarith only [hh,hg]
  have hh := mul_le_mul_of_nonneg_left he hu
  rcases eq_or_lt_of_le (show 0 ≤ d+2*u by positivity) with hl|hl
  · have hz : d = 0 := by linarith
    have hu₀ : u = 0 := by linarith
    simp [hz,hu₀] at hg ⊢
    exact hg
  linarith only [hh,hf,hg,mul_lt_mul_of_pos_left h hl]

theorem Graph.spend (h : Graph W B A z d c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hb : Fits W B (d + 4*u)) (he : Expense W (fun y => F y-A y) z u c) :
    Graph W B F z (d+4*u) c := by
  have hd' : 0 ≤ d+4*u := by positivity
  refine (graph_iff hd').mpr fun y => ?_
  have hh := (graph_iff hd).mp h y
  have hg := (expense_iff hu).mp he y
  have hp := (fits_iff hd).mp (hb.reduce hd (by linarith)) (A y-F y)
  have ht := gauge_lip W (y+B (A y)-z) (y+B (F y)-z) c
  rw [show y+B (A y)-z-(y+B (F y)-z) = B (A y-F y) by rw [map_sub]; abel] at ht
  have hm := gauge_lip W (y-z) (y+B (F y)-z) c
  rw [show y-z-(y+B (F y)-z) = -B (F y) by abel,map_neg,norm_neg] at hm
  refine allowance hd hu hm ((fits_iff hd').mp hb (F y)) ?_
  rw [show W (A y-F y) = - W (F y-A y) by rw [← map_neg,neg_sub],norm_neg] at hp
  have hs : ‖W (F y)‖ ≤ ‖W (A y)‖ + ‖W (F y-A y)‖ := by
    refine (le_of_eq ?_).trans (norm_add_le _ _)
    rw [← map_add,add_sub_cancel]
  linarith only [hs,hp,hg,hh,mul_le_mul_of_nonneg_left ht hd]

theorem Expense.start (h : Expense W A z d c) (hd : 0 ≤ d) (hb : Fits W B (4*d)) :
    Graph W B A z (4*d) c := by
  have hf := Graph.zero W B z 0 c
  rw [← zero_add (4*d)] at hb ⊢
  exact hf.spend le_rfl hd hb (by simpa only [sub_zero] using h)

theorem Expense.add (h : Expense W A z d c) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hf : Expense W F z u c) : Expense W (fun y => A y+F y) z (d+u) c := by
  refine (expense_iff (add_nonneg hd hu)).mpr fun y => ?_
  rw [map_add,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((expense_iff hd).mp h y) ((expense_iff hu).mp hf y))

end Exciton.Glaze
