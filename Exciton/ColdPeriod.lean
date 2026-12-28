module

public import Exciton.GradientTest
public import Exciton.PeriodJump

/-! The finite- and zero-temperature null spaces coincide on an arbitrary connected simple graph. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak Magnet
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X} {e : E} {a b : ℝ}
open EdgeLimit Cold

theorem cold_criterion (h : Connected g U) (ho : Ordinary g) (hm : 0 < m)
    (hv : m < Fintype.card X) (A : E → ℝ) :
    groundCurvature g m U A A < groundCurvature g m U A (-A) ↔ ¬ ∃ u, A = grad g u := by
  have : Nonempty X := Fintype.card_pos_iff.mp (hm.trans hv)
  constructor
  · rintro hh ⟨u,rfl⟩
    rw [grad_neg,flat_cold h hv.le,flat_cold h hv.le] at hh
    exact lt_irrefl _ hh
  intro ha
  obtain ⟨M,hM⟩ := exists_unit h hv.le
  obtain ⟨V,hv',he⟩ := response_law h hv.le hM A
  have hn : ∃ x, Virtual.jump (observations X m) (observations X m) V x ≠ 0 := by
    by_contra! hh
    have hk : ∀ x, observations X m x * V = V * observations X m x :=
      fun x => sub_eq_zero.mp (hh x)
    have hr := skip_cost (commute_drift (rested h hM) hk hv')
    exact period_jump hm hv (test_of_period h ho m ha)
      (fun x => by rw [Matrix.mul_smul,hk,Matrix.smul_mul]) hr
  have hp := mul_pos (show (0:ℂ) < U by exact_mod_cast h.repels) (leak_pos hM.positive hn)
  rw [Complex.real_smul] at he
  rw [← he] at hp
  exact sub_pos.mp (by exact_mod_cast hp)

theorem compare_both (h : Connected g U) (ho : Ordinary g) (hm : 0 < m)
    (hv : m < Fintype.card X) (hb : 0 < β) (A : E → ℝ) :
    ((curvature g m U β A A < curvature g m U β A (-A) ∧
        groundCurvature g m U A A < groundCurvature g m U A (-A)) ↔
      ¬ ∃ u, A = grad g u) ∧
    ((∃ u, A = grad g u) → curvature g m U β A A = 0 ∧ curvature g m U β A (-A) = 0 ∧
      groundCurvature g m U A A = 0 ∧ groundCurvature g m U A (-A) = 0) := by
  refine ⟨by rw [heat_criterion h ho hm hv hb,cold_criterion h ho hm hv,and_self],?_⟩
  rintro ⟨u,rfl⟩
  rw [grad_neg]
  exact ⟨flat_response h.proper hv.le ..,flat_response h.proper hv.le ..,
    flat_cold h hv.le ..,flat_cold h hv.le ..⟩


end Winding

end Exciton
