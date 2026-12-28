module

public import Exciton.ReservoirTower

/-! A comparison with any trial state bounds the full quadratic fluctuation without discarding descendants. -/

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

theorem second_moment (t r : ℝ) :
    ∑ i, D.prob t i * (D.point i-r)^2 = D.variance t + (D.mean t-r)^2 := by
  rw [D.var_eq]
  simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← Finset.sum_mul,D.sum_prob,one_mul]
  simp only [mul_comm (2:ℝ) (D.point _),← mul_assoc,← Finset.sum_mul,mean]
  ring

theorem trial (t : ℝ) (i : D.X) (hc : (Fintype.card D.X:ℝ) ≤ Real.exp c)
    (p : D.X → ℝ) (hh : ∀ j, p j ≤ D.exponent t i - D.exponent t j + B) :
    ∑ j, D.prob t j * p j ≤ c+B := by
  have he : ∑ j, D.prob t j * (p j + (1-c-B)) ≤ 1 := by
    apply le_trans (b:=∑ _ : D.X, Real.exp (-c))
    · refine sum_le_sum fun j _ => ?_
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hh j]) (D.prob_pos t j).le)
        (D.entropy_aux j i t c)
    rw [sum_const,card_univ,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hc
  simp only [mul_add,sum_add_distrib,← Finset.sum_mul,D.sum_prob,one_mul] at he
  linarith

end Data

theorem level_count (n : ℕ) : Fintype.card (Level n) = (n+1)^2 := by
  have hh (k : ℕ) : ∑ i ∈ range k, (2*i+1) = k^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih]
      ring
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2*j+1),hh]

theorem count_exp (n : ℕ) (g : ℝ) :
    (Fintype.card (tower n g).X:ℝ) ≤ Real.exp (2*Real.log (n+1:ℝ)) := by
  change (Fintype.card (Level n):ℝ) ≤ _
  rw [level_count,two_mul,Real.exp_add,Real.exp_log (by positivity : 0 < (n:ℝ)+1)]
  simp [sq]

end Reservoir

end Exciton
