module

public import Exciton.GroupContacts

/-! A bound on the actual number of incident microscopic weak bonds controls both estimates. -/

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

def ports (π : Z → T) (g : Net Z R) (a : T) :=
  univ.filter fun r => a ∈ endpointSet π g r

def Cap (π : Z → T) (g : Net Z R) (d : ℕ) := ∀ a, (ports π g a).card ≤ d

namespace Crossing
variable (h : Crossing π g)
include h

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem cap (hd : Cap π g d) : h.graph.Degree d := by
  intro a
  apply le_trans (b:=(Finset.image (group π g) (ports π g a)).card) _ (card_image_le.trans (hd _))
  apply card_le_card
  intro i hi
  have he : group π g (exampleEdge i) = i := Subtype.ext (represented i).choose_spec
  refine mem_image.mpr ⟨_,?_,he⟩
  exact mem_filter.mpr ⟨mem_univ _,h.graph.in_star.mp hi⟩

omit [Fintype Z] [Fintype T] [DecidableEq Z] in
theorem scale (hd : Cap π g d) (hw : ∀ r, |g.amp r| ≤ 1) :
    Bound (group π g) g (4*d) := by
  intro i
  have hc : (univ.filter fun r => group π g r = i).card ≤ d := by
    refine le_trans (card_le_card ?_) (hd (h.graph.l i))
    intro r hr
    obtain ⟨_,rfl⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_univ r,?_⟩
    change h.graph.l _ ∈ ({π (g.dst r),π (g.src r)} : Finset T)
    rw [← h.all r]
    simp [Links.ends]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun r _ => hw r).trans ?_) (by norm_num)
  simpa using (Nat.cast_le.mpr hc : ((univ.filter fun r => group π g r = i).card : ℝ) ≤ d)

end Crossing


end Embed

end Exciton
