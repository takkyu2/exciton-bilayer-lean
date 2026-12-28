module

public import Exciton.ReservoirData

/-! Magnetization is increasing, with derivative equal to the variance in each finite block. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

namespace Data
variable (D : Data)

theorem rate_weight (t : ℝ) (i : D.X) :
    HasDerivAt (fun u => D.weight u i) (D.weight t i * D.point i) t := by
  simpa [weight,exponent] using (((hasDerivAt_id' t).mul_const (D.point i)).const_add
    (D.logWeight i)).exp

theorem rate_total (t : ℝ) :
    HasDerivAt D.total (D.total t * D.mean t) t := by
  apply (HasDerivAt.fun_sum (u:=univ) fun i _ => D.rate_weight t i).congr_deriv
  rw [mean,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by
    rw [prob,← mul_assoc,mul_div_cancel₀ _ (D.total_pos _).ne']

theorem rate_prob (t : ℝ) (i : D.X) :
    HasDerivAt (fun u => D.prob u i) (D.prob t i * D.diff t i) t := by
  apply ((D.rate_weight t i).div (D.rate_total t) (D.total_pos t).ne').congr_deriv
  have hp := D.total_pos t
  rw [prob,diff]
  field_simp

theorem rate_mean (t : ℝ) : HasDerivAt D.mean (D.variance t) t := by
  apply (HasDerivAt.fun_sum (u:=univ) fun i _ => (D.rate_prob t i).mul_const (D.point i)).congr_deriv
  rw [D.var_eq]
  simp only [diff]
  rw [show (D.mean t)^2 = ∑ i, D.prob t i*D.point i*D.mean t by rw [← Finset.sum_mul,sq]; rfl]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem mean_continuous : Continuous D.mean := continuous_iff_continuousAt.mpr
  fun t => (D.rate_mean t).continuousAt

theorem mean_mono : Monotone D.mean := by
  apply monotone_of_deriv_nonneg fun t => (D.rate_mean t).differentiableAt
  exact fun t => (D.var_nonneg t).trans_eq (D.rate_mean t).deriv.symm

theorem mean_nonneg (h : D.Balanced) (ht : 0 ≤ t) : 0 ≤ D.mean t :=
  le_trans (le_of_eq (Eq.symm h)) (D.mean_mono ht)

theorem mean_le (h : D.Balanced) (he : D.Bounded r) (ht : 0 ≤ t) : D.mean t ≤ r^2*t := by
  have hf (u : ℝ) : ‖deriv D.mean u‖ ≤ r^2 := by
    rw [(D.rate_mean u).deriv,Real.norm_of_nonneg (D.var_nonneg _)]
    exact D.var_bound _ he
  have hh := (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun u _ => (D.rate_mean u).differentiableAt) (fun u _ => hf u)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  rwa [show D.mean 0 = 0 from h,sub_zero,sub_zero,Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (D.mean_nonneg h ht)] at hh

end Data

end Reservoir

end Exciton
