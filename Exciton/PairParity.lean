module

public import Exciton.Layout

/-! Choose the endpoint parity that detects the first contact and misses the other one. -/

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

namespace Layout
variable (D : Layout T Z U)

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem fixed_left (ha : a ∈ G.ends i) :
    doubled (D.parityAt a) * D.pairP G i = D.pairP G i := by
  rw [Links.ends,mem_insert,mem_singleton] at ha
  rw [pairP,← Matrix.mul_assoc]
  rcases ha with rfl | rfl
  · rw [(D.base _).fix]
  have hp := (D.base (G.l i)).well.projection_commutes (D.constant (G.r i) (G.l i)).symm
  rw [hp.symm.eq,Matrix.mul_assoc,(D.base _).fix]

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem fixed_right (ha : a ∈ G.ends i) :
    D.pairP G i * doubled (D.parityAt a) = D.pairP G i := by
  have hc := (D.base (G.l i)).well.projection_commutes (D.constant a (G.l i)).symm
  have hd := (D.base (G.r i)).well.projection_commutes (D.constant a (G.r i)).symm
  exact (hc.mul_left hd).eq.trans (D.fixed_left ha)

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem pair_sign (G : Links T ι) (a : T) (i : ι) :
    Commute (doubled (D.parityAt a)) (D.pairH G i) :=
  (D.constant _ _).add_right (D.constant _ _)

omit [Fintype T] [Fintype ι] in
theorem separator (h : Routed D.label G g α) (θ : R → ℝ) (i j : ι) :
    ∃ S : Mat (Fock Z), Commute S (D.pairH G i) ∧ Commute S (D.pairH G j) ∧
      S * D.pairP G i = D.pairP G i ∧ D.pairP G i * S = D.pairP G i ∧
      Flips S (bundle α g θ i) ∧ (i ≠ j → Commute S (bundle α g θ j)) := by
  obtain ⟨a,ha,he⟩ := G.unique i j
  exact ⟨_,D.pair_sign G a i,D.pair_sign G a j,D.fixed_left ha,D.fixed_right ha,
    h.opposite (D.base a).signs ha θ,fun hij => h.aligned (D.base a).signs (he hij) θ⟩

end Layout


end Embed

end Exciton
