module

public import Exciton.TreeModes

/-! The exact square norm of each mode and a converse estimate for every kernel vector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}


namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

def cost (z : Option K) :=
  (G.sites z).card + (G.exits z).card + (if z = none then 0 else 1)

omit [DecidableEq T] in
theorem mode_score (z : Option K) : score (G.mode z) = G.cost z := by
  rw [score,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ p, ‖G.mode z (stem p)‖ ^ 2) + ∑ l, ‖G.mode z (leaf l)‖ ^ 2) +
    ∑ i, ‖G.mode z (joint i)‖ ^ 2 = _
  have he : ∑ l, (if some l = z then (1 : ℝ) else 0) = if z = none then 0 else 1 := by
    cases z <;> simp
  simp only [mode_joint,norm_zero,zero_pow (by decide : 2 ≠ 0),sum_const_zero,add_zero,
    norm_stem,norm_leaf,ite_pow,one_pow,sum_add_distrib,he,cost,sites,exits,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_add,apply_ite Nat.cast,
    Nat.cast_zero,Nat.cast_one]
  ring

omit [DecidableEq T] [DecidableEq K] in
theorem ordinary_budget (s : Finset (Option T)) :
    (∑ q ∈ s, ‖v (stem q)‖ ^ 2) ≤ score v := by
  rw [score,Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _))
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem site_total (hv : S.Equations v) (p : Option T) :
    (∑ q ∈ G.sites (G.label p), ‖v (stem q)‖ ^ 2) =
      ((G.sites (G.label p)).card : ℝ) * ‖v (stem p)‖ ^ 2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro q hq
    rw [G.same_norm hv q,G.same_norm hv p,(mem_filter.mp hq).2]
end Blocks

end Grove

end Exciton
