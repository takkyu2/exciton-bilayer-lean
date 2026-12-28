module

public import Exciton.SolarScore

/-! Expansion into nonnegative translated Gaussians, grouped by the number of factors chosen. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def factor (R h : ℝ) (s : Finset (Fin n)) :=
  exp (((s.card:ℝ)*h)^2/2 - h * ∑ i ∈ s, node R h i.val)

def coeff (R h : ℝ) (n m : ℕ) := ∑ s : Finset (Fin n) with s.card = m, factor R h s

def gaussian (y : ℝ) := exp (-(y^2)/2)

def bare (R h : ℝ) (n : ℕ) (y : ℝ) := exp (score R h n y - y^2/2)

theorem coeff_nn (R h : ℝ) (n m : ℕ) : 0 ≤ coeff R h n m :=
  sum_nonneg fun _ _ => (exp_pos _).le

theorem coeff_zero (R h : ℝ) (n : ℕ) : coeff R h n 0 = 1 := by
  simp [coeff,sum_filter,factor,card_eq_zero]

theorem expand_score (R h : ℝ) (n : ℕ) (y : ℝ) :
    bare R h n y = ∑ m ∈ range (n+1), coeff R h n m * gaussian (y-m*h) := by
  have he (s : Finset (Fin n)) : (∏ i ∈ s, exp (h*(y-node R h i.val))) * gaussian y =
      factor R h s * gaussian (y-s.card*h) := by
    rw [← Real.exp_sum,gaussian,factor,gaussian,← exp_add,← exp_add,← mul_sum,
      sum_sub_distrib,sum_const,nsmul_eq_mul]
    congr 1
    ring
  have hi : ∀ s ∈ (univ : Finset (Finset (Fin n))), s.card ∈ range (n+1) := by
    intro s _
    simpa only [mem_range,Nat.lt_succ_iff,Fintype.card_fin] using
      (show s.card ∈ range (Fintype.card (Fin n)+1) from
        mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))
  rw [bare,sub_eq_add_neg,exp_add,score,Real.exp_sum]
  have ht (t : ℝ) : exp (soft t) = 1+exp t := exp_log (by positivity)
  simp only [ht]
  rw [prod_one_add,powerset_univ,sum_mul,← neg_div]
  change (∑ s : Finset (Fin n), (∏ i ∈ s, exp (h*(y-node R h i.val))) * gaussian y) = _
  simp only [he]
  rw [← sum_fiberwise_of_maps_to hi]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff,sum_mul]
  exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]

theorem coeff_test (R h : ℝ) (hm : m ≤ n) (x : ℝ) :
    coeff R h n m * gaussian (x-m*h) ≤ bare R h n x := by
  rw [expand_score]
  exact single_le_sum (f:=fun k => coeff R h n k * gaussian (x-k*h))
    (fun _ _ => mul_nonneg (coeff_nn ..) (exp_pos _).le)
    (mem_range.mpr (Nat.lt_succ_of_le hm))

end Exciton.Solis
