module

public import Exciton.CoupledAccurate

/-! An independent finite spin block, including multiplicities, with a real longitudinal tilt. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

structure Data where
  X : Type
  [fin : Fintype X]
  [exists_state : Nonempty X]
  point : X → ℝ
  logWeight : X → ℝ

attribute [instance] Data.fin Data.exists_state

namespace Data
variable (D : Data)

def exponent (t : ℝ) (i : D.X) := D.logWeight i + t * D.point i
def weight (t : ℝ) (i : D.X) := Real.exp (D.exponent t i)
def total (t : ℝ) := ∑ i, D.weight t i
def prob (t : ℝ) (i : D.X) := D.weight t i / D.total t

def mean (t : ℝ) := ∑ i, D.prob t i * D.point i
def diff (t : ℝ) (i : D.X) := D.point i - D.mean t
def variance (t : ℝ) := ∑ i, D.prob t i * (D.diff t i)^2

def Bounded (r : ℝ) := ∀ i, |D.point i| ≤ r
def Balanced := D.mean 0 = 0
def Adjacent (t a : ℝ) := ∃ i j : D.X,
  D.point i - D.point j = 1 ∧ a ≤ D.prob t i ∧ a ≤ D.prob t j

theorem weight_pos (t : ℝ) (i : D.X) : 0 < D.weight t i := Real.exp_pos _
theorem total_pos (t : ℝ) : 0 < D.total t :=
  sum_pos (fun i _ => D.weight_pos t i) univ_nonempty

theorem prob_pos (t : ℝ) (i : D.X) : 0 < D.prob t i :=
  div_pos (D.weight_pos t i) (D.total_pos t)

theorem sum_prob (t : ℝ) : ∑ i, D.prob t i = 1 := by
  rw [show (∑ i, D.prob t i) = D.total t / D.total t by simp only [prob,← Finset.sum_div,total]]
  exact div_self (D.total_pos _).ne'

theorem mean_bound (t : ℝ) (h : D.Bounded r) : |D.mean t| ≤ r := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ i, D.prob t i*r)
  · refine sum_le_sum (fun i _ => ?_)
    rw [abs_mul,abs_of_pos (D.prob_pos ..)]
    exact mul_le_mul_of_nonneg_left (h i) (D.prob_pos ..).le
  rw [← Finset.sum_mul,D.sum_prob,one_mul]

theorem diff_bound (t : ℝ) (h : D.Bounded r) (i : D.X) : |D.diff t i| ≤ 2*r :=
  (abs_sub ..).trans ((add_le_add (h i) (D.mean_bound t h)).trans_eq (two_mul _).symm)

theorem centered (t : ℝ) : ∑ i, D.prob t i * D.diff t i = 0 := by
  simp only [diff,mul_sub,sum_sub_distrib,← Finset.sum_mul,D.sum_prob,one_mul,mean,sub_self]

theorem var_nonneg (t : ℝ) : 0 ≤ D.variance t :=
  sum_nonneg fun _ _ => mul_nonneg (D.prob_pos ..).le (sq_nonneg _)

theorem var_eq (t : ℝ) : D.variance t = (∑ i, D.prob t i * (D.point i)^2) - (D.mean t)^2 := by
  simp only [variance,diff,sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,D.sum_prob,one_mul]
  simp only [mul_comm (2:ℝ) (D.point _),← mul_assoc,← Finset.sum_mul,mean]
  ring

theorem var_bound (t : ℝ) (h : D.Bounded r) : D.variance t ≤ r^2 := by
  rw [D.var_eq]
  apply (sub_le_self _ (sq_nonneg _)).trans
  apply le_trans (b:=∑ i, D.prob t i*r^2)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2) (D.prob_pos ..).le
  rw [← Finset.sum_mul,D.sum_prob,one_mul]

end Data

end Reservoir

end Exciton
