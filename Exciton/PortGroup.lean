module

public import Exciton.GroupContacts

/-! An orientation of the physical contacts using the source of a representative weak edge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}


namespace Crossing

def directGraph (hc : Crossing π g) : Links T (Pairs π g) where
  l := hc.graph.r
  r := hc.graph.l
  proper j := (hc.graph.proper j).symm
  simple := by
    intro i j he
    apply hc.graph.simple
    change ({hc.graph.r i,hc.graph.l i} : Finset T) = {hc.graph.r j,hc.graph.l j} at he
    simpa only [Finset.pair_comm (hc.graph.r i),Finset.pair_comm (hc.graph.r j)] using he

variable (hc : Crossing π g)

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem directs : Routed π hc.directGraph g (group π g) := by
  intro r
  rw [← hc.all r]
  exact Finset.pair_comm _ _

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem incidence (i : Pairs π g) : hc.directGraph.ends i = i.val :=
  (Finset.pair_comm _ _).trans (represented i).choose_spec

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem direction (i : Pairs π g) {r : R} (hr : group π g r = i) :
    (π (g.src r) = hc.directGraph.l i ∧ π (g.dst r) = hc.directGraph.r i) ∨
    (π (g.src r) = hc.directGraph.r i ∧ π (g.dst r) = hc.directGraph.l i) := by
  have hm := hc.directs.at_ends hr
  simp only [Links.ends,mem_insert,mem_singleton] at hm
  obtain ⟨ha|ha,hb|hb⟩ := hm
  · exact (hc r (ha.trans hb.symm)).elim
  · exact .inr ⟨hb,ha⟩
  · exact .inl ⟨hb,ha⟩
  exact (hc r (ha.trans hb.symm)).elim

end Crossing

end Embed

end Exciton
