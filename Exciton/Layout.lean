module

public import Exciton.Island
public import Exciton.Routing

/-! A partition of the physical sites gives commuting positive terms and their local projectors. -/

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

omit [Fintype Z] [Fintype T] [DecidableEq T] [DecidableEq Z] in
theorem label_p (a : T) (x : (D.piece a).X) : D.label ((D.piece a).p x) = a :=
  (D.range a _).mp ⟨x,rfl⟩

def A (a : T) := (D.piece a).localH
def P (a : T) := (D.piece a).proj
def parityAt (a : T) := (D.piece a).sign
def total := ∑ a, D.A a
def pairH (G : Links T ι) (i : ι) := D.A (G.l i) + D.A (G.r i)
def pairP (G : Links T ι) (i : ι) := D.P (G.l i) * D.P (G.r i)
def uniform (γ : ℝ) := 0 < γ ∧ ∀ a, γ ≤ (D.piece a).gap

omit [Fintype T] [DecidableEq T] in
theorem base (a : T) :
    Placed (fun z => D.label z = a) (D.A a) (D.P a) (D.parityAt a) (D.piece a).gap := by
  rw [show (fun z => D.label z = a) = (fun z => z ∈ Set.range (D.piece a).p)
    from funext fun z => propext (D.range a z).symm]
  exact (D.piece a).done

omit [Fintype T] [DecidableEq T] in
theorem commuting (a c : T) : Commute (D.A a) (D.A c) := by
  by_cases he : a = c
  · rw [he]
  apply disjoint_isolated
  intro x y hh
  exact he ((D.label_p a x).symm.trans ((congrArg D.label hh).trans (D.label_p c y)))

omit [Fintype T] [DecidableEq T] in
theorem constant (a c : T) : Commute (doubled (D.parityAt a)) (D.A c) := by
  apply (D.base a).signs.fixed
  intro x y
  simp only [D.label_p]

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem joint (G : Links T ι) (hg : D.uniform γ) (i : ι) :
    Well (D.pairH G i) (D.pairP G i) γ :=
  joined_well ((D.piece _).lower hg.1 (hg.2 _)) ((D.piece _).lower hg.1 (hg.2 _)) (D.commuting _ _)

end Layout


end Embed

end Exciton
