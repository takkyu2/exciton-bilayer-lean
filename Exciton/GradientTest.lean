module

public import Exciton.PeriodTest

/-! The null space of the finite-temperature response difference consists of exact potentials. -/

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
open Cold EdgeLimit

theorem flat_response (h : Proper g) (hm : m ≤ Fintype.card X) (U β : ℝ)
    (u v : X → ℝ) :
    curvature g m U β (grad g u) (grad g v) = 0 := by
  have he : currentSum g m U β (grad g u) (grad g v) = 0 := by
    funext z
    have ht (i : E) := charge_bond g m β (grad g u) (grad g v) z i
      (u:=u) (v:=-v) rfl (by simp [grad]; ring)
    have ht' := trace_bracket (charge m u (-v)) (matrix g m U β (grad g u) (grad g v) z)
    unfold currentSum
    rw [show ∑ i, current g m β (grad g u) (grad g v) z i =
        bracket (charge m u (-v)) (matrix g m U β (grad g u) (grad g v) z) by
      simp only [matrix,map_add,map_sum,charge_local,zero_add,ht]]
    exact ht'
  rw [curvature_eq h hm,he]
  simp

theorem flat_cold (h : Connected g U) (hm : m ≤ Fintype.card X) (u v : X → ℝ) :
    groundCurvature g m U (grad g u) (grad g v) = 0 :=
  tendsto_nhds_unique (finite_limit h hm _ _).2.2
    (tendsto_const_nhds.congr (fun β => (flat_response h.proper hm U β u v).symm))

omit [Fintype X] [DecidableEq X] [Fintype E] in
theorem grad_neg (g : Net X E) (u : X → ℝ) : -grad g u = grad g (-u) := by
  funext i
  simp [grad]; ring

theorem heat_criterion (h : Connected g U) (ho : Ordinary g) (hm : 0 < m)
    (hv : m < Fintype.card X) (hb : 0 < β) (A : E → ℝ) :
    curvature g m U β A A < curvature g m U β A (-A) ↔ ¬ ∃ u, A = grad g u := by
  have : Nonempty X := Fintype.card_pos_iff.mp (hm.trans hv)
  constructor
  · rintro hh ⟨u,rfl⟩
    rw [grad_neg,flat_response h.proper hv.le,flat_response h.proper hv.le] at hh
    exact lt_irrefl _ hh
  intro ha
  obtain ⟨x,y,hxy,a,hn,hx⟩ := test_of_period h ho m ha
  exact cycle h.proper hm hv h.repels hb hxy hn (hx.insert (path_smooth ..) β)


end Winding

end Exciton
