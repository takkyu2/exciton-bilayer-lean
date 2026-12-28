module

public import Exciton.ReservoirTransform

/-! A product estimate with separately accumulating growth and errors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

structure Tracks (x y : ℂ) (a b : ℝ) : Prop where
  first : ‖x‖ ≤ Real.exp a
  last : ‖y‖ ≤ Real.exp a
  cost : ‖x-y‖ ≤ Real.exp a * b

namespace Tracks
variable {x y : ℂ}

theorem one : Tracks 1 1 0 0 := by constructor <;> simp

theorem mul (h : Tracks x y a b) (k : Tracks z w t u) :
    Tracks (x*z) (y*w) (a+t) (b+u) := by
  constructor
  · rw [norm_mul,Real.exp_add]
    exact mul_le_mul h.first k.first (norm_nonneg _) (Real.exp_pos _).le
  · rw [norm_mul,Real.exp_add]
    exact mul_le_mul h.last k.last (norm_nonneg _) (Real.exp_pos _).le
  rw [show x*z-y*w = (x-y)*z + y*(z-w) by ring,Real.exp_add]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  have hp := (norm_nonneg _).trans h.cost
  apply (add_le_add (mul_le_mul h.cost k.first (norm_nonneg _) hp)
    (mul_le_mul h.last k.cost (norm_nonneg _) (Real.exp_pos _).le)).trans_eq
  ring

theorem prod {T : Type} (S : Finset T) {x y : T → ℂ} {a b : T → ℝ}
    (h : ∀ i ∈ S, Tracks (x i) (y i) (a i) (b i)) :
    Tracks (∏ i ∈ S, x i) (∏ i ∈ S, y i) (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one
  | insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Tracks

end Reservoir

end Exciton
