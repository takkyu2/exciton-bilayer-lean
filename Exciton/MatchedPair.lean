module

public import Exciton.LinkCover

/-! Recover both endpoints of each contact in the local coordinates of the two islands. -/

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

abbrev X₁ (G : Links T ι) (i : ι) := (D.piece (G.l i)).X
abbrev X₂ (G : Links T ι) (i : ι) := (D.piece (G.r i)).X
abbrev p₁ (G : Links T ι) (i : ι) : D.X₁ G i → Z := (D.piece (G.l i)).p
abbrev p₂ (G : Links T ι) (i : ι) : D.X₂ G i → Z := (D.piece (G.r i)).p

omit [Fintype T] [Fintype ι] [Fintype Z] [DecidableEq Z] [DecidableEq ι] in
theorem pair_inj (G : Links T ι) (i : ι) : Function.Injective (Sum.elim (D.p₁ G i) (D.p₂ G i)) := by
  have hn (x : D.X₁ G i) (y : D.X₂ G i) : D.p₁ G i x ≠ D.p₂ G i y :=
    fun he => G.proper i ((D.label_p _ x).symm.trans ((congrArg D.label he).trans (D.label_p _ y)))
  rintro (x|y) (x'|y') he
  · exact congrArg Sum.inl ((D.piece (G.l i)).injective he)
  · exact (hn x y' he).elim
  · exact (hn x' y he.symm).elim
  exact congrArg Sum.inr ((D.piece (G.r i)).injective he)

omit [Fintype T] [Fintype ι] [Fintype Z] [Fintype R] [DecidableEq Z] [DecidableEq ι] in
theorem covered (h : Routed D.label G g α) (i : ι) :
    Covered (D.p₁ G i) (D.p₂ G i) g α i := by
  intro r hr
  have ⟨ha,hb⟩ := h.at_ends hr
  simp only [Links.ends,mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact (h.unique r (ha.trans hb.symm)).elim
  · obtain ⟨x,hx⟩ := (D.range _ _).mpr ha
    obtain ⟨y,hy⟩ := (D.range _ _).mpr hb
    exact ⟨x,y,Or.inl ⟨hx.symm,hy.symm⟩⟩
  · obtain ⟨x,hx⟩ := (D.range _ _).mpr hb
    obtain ⟨y,hy⟩ := (D.range _ _).mpr ha
    exact ⟨x,y,Or.inr ⟨hy.symm,hx.symm⟩⟩
  exact (h.unique r (ha.trans hb.symm)).elim

end Layout


end Embed

end Exciton
