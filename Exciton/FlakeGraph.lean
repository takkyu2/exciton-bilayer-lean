module

public import Exciton.FlakeJet

/-! Weighted Hessian bounds for the logarithm of a sum. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I : Type} [Fintype I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E}


variable [Nonempty I]

theorem avgH_graph (hb : Fits W B d) (U : I → E → ℝ)
    (hg : ∀ i x, Graph W B (J i x) z d c) (x : E) :
    Graph W B (averageH U J x) z d c := by
  intro y
  simp only [avgH_apply]
  exact Graph.mix hb (fun i _ => (freq_pos U x i).le) (freq_sum U x)
    (G:=fun i => J i x) (fun i _ => hg i x) y

theorem penalty_graph (hd : 0 ≤ d) (hu : 0 ≤ u) (hb : Fits W B (d+4*u))
    (hg : ∀ i x, Graph W B (J i x) z d c)
    (hc : ∀ x, Expense W (penalty (freq U x) (fun i => G i x)) z u c) (x : E) :
    Graph W B (rangeH U G J x) z (d+4*u) c := by
  have ha := avgH_graph (hb.reduce hd (by linarith)) U hg x
  refine ha.spend hd hu hb (Expense.iff.mpr fun y => ?_)
  rw [rangeH,LinearMap.sub_apply,sub_right_comm,sub_self,zero_sub,map_neg,norm_neg]
  exact Expense.iff.mp (hc x) y

omit [Nonempty I] in
theorem penalty_cost
    (hc : ∀ y, ‖W (penalty ρ q y)‖ ≤ u * ‖W y‖) :
    Expense W (penalty ρ q) 0 u 0 := by
  refine Expense.iff.mpr fun y => ?_
  rw [sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc y) _


end Exciton.Glaze
