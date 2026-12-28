module

public import Exciton.Reach

/-! An exploration with two choices at each step. The required smallness is linear in the degree. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

def cost (C : ℕ) : ℝ := 1 / (C + 1 : ℝ)
def miss (C : ℕ) : ℝ := Real.exp (cost C)
def useEdge (C : ℕ) : ℝ := C + 2
def small (C : ℕ) : ℝ := 1 / (18 * useEdge C)
def radius (C : ℕ) : ℝ := 216 * useEdge C
def allowance (C : ℕ) : ℝ := 1 / (radius C + 1)

theorem use_pos (C : ℕ) : 0 < useEdge C := by unfold useEdge; positivity
theorem cost_pos (C : ℕ) : 0 < cost C := by unfold cost; positivity
theorem radius_gt (C : ℕ) : 1 < radius C := by
  unfold radius useEdge
  linarith [(Nat.cast_nonneg (α := ℝ) C)]
theorem miss_pos (C : ℕ) : 0 < miss C := Real.exp_pos _
theorem small_pos (C : ℕ) : 0 < small C := by unfold small useEdge; positivity
theorem allowance_pos (C : ℕ) : 0 < allowance C := by unfold allowance radius useEdge; positivity
theorem allowance_le_cost (C : ℕ) : allowance C ≤ cost C := by
  apply one_div_le_one_div_of_le (by positivity)
  unfold radius useEdge
  linarith [(Nat.cast_nonneg (α := ℝ) C)]

theorem inverse_sum (C : ℕ) : 1 / miss C + 1 / useEdge C ≤ 1 := by
  have h := Real.add_one_le_exp (cost C)
  have h' : 0 < cost C + 1 := by have := cost_pos C; positivity
  refine (add_le_add_left (one_div_le_one_div_of_le h' h) _).trans ?_
  unfold cost useEdge
  field_simp
  linarith

theorem miss_pow {C D k : ℕ} (h : D ≤ C * (k + 1)) :
    miss C ^ D ≤ 3 ^ (k + 1) := by
  have h' : (D : ℝ) ≤ (C + 1 : ℝ) * ↑(k + 1) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_right _ (Nat.le_succ C))
  rw [miss,← Real.exp_nat_mul]
  refine (Real.exp_le_exp.mpr (show (D : ℝ) * cost C ≤ ↑(k + 1 : ℕ) from ?_)).trans ?_
  · rw [cost,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),mul_comm]
    exact h'
  rw [← mul_one ((↑(k+1 : ℕ)) : ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

def budget (C n D k : ℕ) := (2:ℝ) ^ n * miss C ^ D * useEdge C ^ k

theorem budget_pos (C n D k : ℕ) : 0 < budget C n D k := by
  have := miss_pos C
  have := use_pos C
  unfold budget
  positivity

theorem spend {C n D k : ℕ} {N x : ℝ} (hN : 0 ≤ N) (hn : n ≤ k) (hD : D ≤ C * (k+1))
    (h : x ≤ N * miss C ^ D * small C ^ k) :
    x * budget C n D k ≤ 9 * N := by
  refine (mul_le_mul_of_nonneg_right h (budget_pos C n D k).le).trans ?_
  have h₁ := miss_pow hD
  have h₂ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hn
  have h₃ := use_pos C
  have h₄ := small_pos C
  have h₅ := miss_pos C
  unfold budget
  calc
    _ ≤ N * 3 ^ (k+1) * small C ^ k * (2 ^ k * 3 ^ (k+1) * useEdge C ^ k) := by gcongr
    _ = 9 * N * (18 * useEdge C * small C) ^ k := by
      rw [pow_succ,show (18:ℝ) = 2 * 3 * 3 by norm_num]
      simp only [mul_pow]
      ring
    _ = 9 * N := by
      rw [small,mul_one_div_cancel (by positivity),one_pow,mul_one]

theorem fork {C n D k : ℕ} {N x y : ℝ} (hN : 0 ≤ N)
    (hx : x * budget C n (D+1) k ≤ 9 * N)
    (hy : y * budget C n D (k+1) ≤ 9 * N) :
    (x + y) * budget C n D k ≤ 9 * N := by
  have h₁ : x * budget C n D k ≤ 9 * N * (1 / miss C) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (miss_pos _)]
    convert hx using 1
    unfold budget
    rw [pow_succ]
    ring
  have h₂ : y * budget C n D k ≤ 9 * N * (1 / useEdge C) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (use_pos _)]
    simpa only [budget,pow_succ,mul_assoc] using hy
  rw [add_mul]
  refine (add_le_add h₁ h₂).trans ?_
  rw [← mul_add]
  exact mul_le_of_le_one_right (by positivity) (inverse_sum C)

end Expansion
end Exciton
