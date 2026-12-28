module

public import Exciton.ReservoirMean

/-! An entropy estimate from one saturated configuration and the size of the block. -/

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

theorem dominates (i : D.X) (t : ℝ) : D.weight t i ≤ D.total t :=
  single_le_sum (f:=D.weight t) (fun _ _ => (D.weight_pos ..).le) (mem_univ i)

theorem entropy_aux (i j : D.X) (t c : ℝ) :
    D.prob t i * (1+D.exponent t j-D.exponent t i-c) ≤ Real.exp (-c) := by
  rw [prob,div_mul_eq_mul_div,div_le_iff₀ (D.total_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (D.dominates j t) (Real.exp_pos (-c)).le)
  rw [weight,weight,← Real.exp_add,
    show -c+D.exponent t j = D.exponent t i + (D.exponent t j-D.exponent t i-c) by ring,
    Real.exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (D.exponent t j-D.exponent t i-c)]) (Real.exp_pos _).le

theorem gap_cost (t : ℝ) (j : D.X)
    (hs : (Fintype.card D.X:ℝ) ≤ Real.exp c) (hb : ∀ i, D.logWeight i ≤ B) :
    t * (D.point j - D.mean t) ≤ B - D.logWeight j + c := by
  have he : ∑ i, D.prob t i * (1 + D.logWeight j + t*D.point j - B - c - t*D.point i) ≤ 1 := by
    apply le_trans (b:=∑ _ : D.X, Real.exp (-c))
    · apply sum_le_sum
      intro i _
      exact le_trans (mul_le_mul_of_nonneg_left (by unfold exponent; linarith [hb i])
        (D.prob_pos t i).le) (D.entropy_aux i j t c)
    rw [sum_const,card_univ,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr hs
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,D.sum_prob,one_mul,
    mul_left_comm _ t,← Finset.mul_sum] at he
  unfold mean
  linarith

end Data

end Reservoir

end Exciton
