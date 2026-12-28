module

public import Exciton.TreeBudget

/-! Upper bound via disjoint ordinary components on the two sides of each cut. -/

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

theorem split_budget (hv : S.Equations v) (l : K) :
    ((G.sites (some l)).card : ℝ) * ‖v (stem (some (S.pin l)))‖ ^ 2 +
     ((G.sites (G.label (S.parent (S.pin l)))).card : ℝ) * ‖v (stem (S.parent (S.pin l)))‖ ^ 2
     ≤ score v := by
  have hd : Disjoint (G.sites (some l)) (G.sites (G.label (S.parent (S.pin l)))) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact G.separate l ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
  have he := ordinary_budget (v:=v) (G.sites (some l) ∪ G.sites (G.label (S.parent (S.pin l))))
  have hr := G.site_total hv (some (S.pin l))
  rw [G.fresh] at hr
  rw [sum_union hd,hr,G.site_total hv] at he
  exact he

def Wide (a : ℝ) := ∀ z, a ≤ (G.sites z).card
def Short (b : ℝ) := ∀ z, (G.cost z : ℝ) ≤ b

theorem mode_upper (ha : 0 < a) (hw : G.Wide a) (hv : S.Equations v)
    (x : Node T K) : ‖v x‖ ^ 2 ≤ 2/a * score v := by
  rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
  rcases x with ((p|l)|i)
  · have h := ordinary_budget (v:=v) (G.sites (G.label p))
    rw [G.site_total hv] at h
    change a * ‖v (stem p)‖^2 ≤ _
    have hh := (mul_le_mul_of_nonneg_right (hw (G.label p)) (sq_nonneg _)).trans h
    linarith [show 0 ≤ score v by unfold score; positivity]
  · change a * ‖v (leaf l)‖^2 ≤ _
    rw [S.branch_value hv,norm_neg]
    have h := (add_le_add (mul_le_mul_of_nonneg_right (hw (some l)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (hw _) (sq_nonneg _))).trans (G.split_budget hv l)
    rw [← mul_add] at h
    have hc (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2) (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
    exact (mul_le_mul_of_nonneg_left (hc _ _) ha.le).trans (by linarith)
  change a * ‖v (joint i)‖^2 ≤ _
  rw [S.joint_zero hv,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  unfold score
  positivity

theorem top (ht : 0 < t) (ha : 0 < a) (hw : G.Wide a) (x : Node T K) :
    weightAt (S.net t) x ≤ 2 / a :=
  test_upper _ _ (by positivity) fun _ hv => G.mode_upper ha hw ((S.tree_kernel ht).mp hv) x

end Blocks

end Grove

end Exciton
