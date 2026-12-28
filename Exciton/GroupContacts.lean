module

public import Exciton.PhysicalPressure

/-! Group all weak edges canonically by the unordered physical pair, with no choice of ordering assumed. -/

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

def endpointSet (π : Z → T) (g : Net Z R) (r : R) : Finset T :=
  {π (g.dst r),π (g.src r)}

abbrev Pairs (π : Z → T) (g : Net Z R) :=
  ↥(univ.image (endpointSet π g))

def group (π : Z → T) (g : Net Z R) (r : R) : Pairs π g :=
  ⟨endpointSet π g r,mem_image_of_mem _ (mem_univ _)⟩

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem represented (i : Pairs π g) : ∃ r, endpointSet π g r = i.val := by
  obtain ⟨r,_,he⟩ := mem_image.mp i.property
  exact ⟨r,he⟩

def exampleEdge (i : Pairs π g) := (represented i).choose

def Crossing (π : Z → T) (g : Net Z R) := ∀ r, π (g.dst r) ≠ π (g.src r)

namespace Crossing
variable (h : Crossing π g)

def graph (h : Crossing π g) : Links T (Pairs π g) where
  l i := π (g.dst (exampleEdge i))
  r i := π (g.src (exampleEdge i))
  proper _ := h _
  simple := by
    intro i j he
    exact Subtype.ext ((represented i).choose_spec.symm.trans
      (he.trans (represented j).choose_spec))

include h
omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem all : Routed π h.graph g (group π g) := fun r => (represented (group π g r)).choose_spec

end Crossing


end Embed

end Exciton
