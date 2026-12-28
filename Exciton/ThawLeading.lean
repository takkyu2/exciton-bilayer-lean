module

public import Exciton.ThawTaylor
public import Exciton.ThawSteps

/-! A full graph of twisted cosine bonds gives the same scalar estimate in any direction. -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real
variable {S C e v l t p q s d : ℝ}

variable {I : Type} [Fintype I] {K U : I → ℝ}

def leading (K X U : I → ℝ) (t : ℝ) := -∑ i, K i*(1-cos (X i-t*U i))

theorem leading_step (hk : ∀ i, 0 ≤ K i) (hu : ∀ i, |U i| ≤ 1/10^12)
    (ht : ∑ i, K i*(U i)^2 = (1/4:ℝ)^2)
    (hr : 0 < r) (hs : r * ∑ i, K i ≤ 1/10^5) (X : I → ℝ) :
    QuadraticAt (leading K X U) (∑ i, K i*(sin (X i)*U i))
      (∑ i, K i*(-cos (X i)*(U i)^2/2)) r := by
  constructor
  · apply (abs_sum_le_sum_abs ..).trans
    have he (i : I) (_ : i ∈ (Finset.univ : Finset I)) : |K i*(-cos (X i)*(U i)^2/2)| ≤ K i*(U i)^2/2 := by
      rw [abs_mul,abs_of_nonneg (hk i),abs_div,abs_mul,abs_neg,abs_pow,sq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      rw [← mul_div_assoc,← mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hk i) (abs_cos_le_one _)) (sq_nonneg _)) (by norm_num)
    apply (sum_le_sum he).trans
    rw [← sum_div,ht]; norm_num
  · rw [abs_mul,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ?_) hr.le).trans hs
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_nonneg (hk i),abs_mul]
    exact mul_le_of_le_one_right (hk i) ((mul_le_of_le_one_left (abs_nonneg _)
      (abs_sin_le_one _)).trans ((hu i).trans (by norm_num)))
  intro t ht'
  unfold leading
  simp only [zero_mul,sub_zero,← sum_neg_distrib,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  refine le_trans (b:=∑ i, t^2/10^10*(K i*(U i)^2)) (sum_le_sum (fun i _ => ?_)) ?_
  · rw [show -(K i*(1-cos (X i-t*U i)))- -(K i*(1-cos (X i)))-
        t*(K i*(sin (X i)*U i))-t^2*(K i*(-cos (X i)*(U i)^2/2)) =
        K i*(cos (X i-t*U i)-cos (X i)-t*(sin (X i)*U i)-t^2*(-cos (X i)*(U i)^2/2)) by ring,
      abs_mul,abs_of_nonneg (hk i)]
    exact (mul_le_mul_of_nonneg_left (cos_local (X i) (hu i) ht') (hk i)).trans_eq (by ring)
  rw [← mul_sum,ht]
  linarith [sq_nonneg t]

end Exciton.Glide
