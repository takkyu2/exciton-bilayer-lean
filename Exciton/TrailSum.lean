module

public import Exciton.HaloSeries

/-! Summation rules for mixed differences. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

variable {J : Type} {B : J → (I → ℝ) → ℝ} {H : J → I → I → ℝ}

theorem FlatBound.sum (S : Finset J) (hb : ∀ j, FlatBound (B j) (H j)) :
    FlatBound (fun t => ∑ j ∈ S, B j t) (fun i o => ∑ j ∈ S, H j i o) := by
  intro t i o u v hu hv
  simp only [diff,← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => hb j t i o u v hu hv)

theorem FlatBound.bound {K' : I → I → ℝ} (hf : FlatBound F K)
    (h : ∀ i j, K i j ≤ K' i j) : FlatBound F K' := by
  intro x i j u v hu hv
  exact (hf x i j u v hu hv).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)) (abs_nonneg _))

theorem FlatBound.const_add (c : ℝ) (hf : FlatBound F K) :
    FlatBound (fun t => c + F t) K := by
  intro x i j u v hu hv
  simp only [diff,add_sub_add_left_eq_sub]
  exact hf _ _ _ _ _ hu hv

end Knots

end Exciton
