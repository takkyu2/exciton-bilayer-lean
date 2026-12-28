module

public import Exciton.ReservoirData

/-! Two adjacent eigenvalues force a uniform positive fluctuation at bounded fields. -/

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

theorem prob_floor (hc : (Fintype.card D.X:ℝ) ≤ Real.exp c)
    (h : ∀ j, |D.exponent t j| ≤ r) (i : D.X) :
    Real.exp (-(2*r+c)) ≤ D.prob t i := by
  rw [prob,le_div_iff₀ (D.total_pos _)]
  have hl : D.total t ≤ Real.exp c * Real.exp r := by
    apply le_trans (b:=∑ _ : D.X, Real.exp r)
    · exact sum_le_sum fun j _ => Real.exp_le_exp.mpr ((le_abs_self _).trans (h j))
    rw [sum_const,card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le).trans
  rw [← Real.exp_add,← Real.exp_add,weight,Real.exp_le_exp]
  linarith [(abs_le.mp (h i)).1]

theorem var_item (i : D.X) (t : ℝ) : D.prob t i * (D.diff t i)^2 ≤ D.variance t :=
  single_le_sum (f:=fun i => D.prob t i * (D.diff t i)^2)
    (fun _ _ => mul_nonneg (D.prob_pos ..).le (sq_nonneg _)) (mem_univ i)

theorem var_floor (h : D.Adjacent t a) (ha : 0 ≤ a) : a/4 ≤ D.variance t := by
  obtain ⟨i,j,he,hi,hj⟩ := h
  have hh := (add_le_add (mul_le_mul_of_nonneg_right hi (sq_nonneg (D.diff t i)))
    (mul_le_mul_of_nonneg_right hj (sq_nonneg (D.diff t j)))).trans
      (add_le_add (D.var_item i t) (D.var_item j t))
  have hx : D.diff t i - D.diff t j = 1 := by unfold diff; linarith
  have hy : 1/2 ≤ (D.diff t i)^2 + (D.diff t j)^2 := by
    nlinarith [sq_nonneg (D.diff t i + D.diff t j)]
  linarith [mul_le_mul_of_nonneg_left hy ha]

end Data

end Reservoir

end Exciton
