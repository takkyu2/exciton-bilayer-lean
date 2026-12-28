module

public import Exciton.ReservoirVariance

/-! Uniform second moment of the total magnetization in the full two-spin multiplet. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled
variable {v g : ℝ}

theorem tower_trial (n : ℕ) (hg : 0 < g) (hv : 0 ≤ v) (hu : v ≤ n) :
    ∃ i : (tower n g).X, g*(v^2-(n+1)) ≤ (tower n g).exponent (2*g*v) i := by
  let j := ⌊v⌋₊
  have hj : (j:ℝ) ≤ v := Nat.floor_le hv
  have hj' : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
  have he : j ≤ n := by exact_mod_cast hj.trans hu
  let i : Level n := ⟨⟨j,Nat.lt_succ_of_le he⟩,0⟩
  refine ⟨i,?_⟩
  change _ ≤ -g * cost i + 2*g*v*state i
  simp only [cost,state,i,Fin.val_zero,Nat.cast_zero,sub_zero]
  have hh : (v-j)^2 + j ≤ n+1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hh hg.le]

theorem tower_var (n : ℕ) (hg : 0 < g) (hv : 0 ≤ v) (hu : v ≤ n) :
    (tower n g).variance (2*g*v) + ((tower n g).mean (2*g*v)-v)^2 ≤ noise n g := by
  obtain ⟨i,hi⟩ := tower_trial n hg hv hu
  let D := tower n g
  have hh (j : D.X) :
      g * (D.point j-v)^2 ≤ D.exponent (2*g*v) i - D.exponent (2*g*v) j + g*(n+1) := by
    change g*(state (n:=n) j-v)^2 ≤ D.exponent (2*g*v) i -
      (-g*cost j+2*g*v*state j) + g*(n+1)
    have he : state (n:=n) j ^2 ≤ cost j := by
      change ((j.1.val:ℝ)-j.2.val)^2 ≤ (j.1.val:ℝ)*(j.1.val+1:ℝ)
      have hk : (j.2.val:ℝ) ≤ 2*j.1.val := by exact_mod_cast (Nat.le_of_lt_succ j.2.isLt)
      nlinarith [Nat.cast_nonneg (α:=ℝ) j.1.val,Nat.cast_nonneg (α:=ℝ) j.2.val]
    change _ ≤ D.exponent _ i at hi
    linarith [mul_le_mul_of_nonneg_left he hg.le]
  have ht := D.trial (2*g*v) i (count_exp n g) (fun j => g * (D.point j-v)^2) hh
  simp only [mul_left_comm _ g,← Finset.mul_sum,D.second_moment] at ht
  apply le_of_mul_le_mul_left _ hg
  rw [noise,mul_add g (_ / g),mul_div_cancel₀ _ hg.ne']
  exact ht

end Reservoir

end Exciton
