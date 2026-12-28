module

public import Exciton.MatchedPair
public import Exciton.RebuildSpin

/-! Identification of each quadratic term in the canonical pressure estimate, before any particle restriction. -/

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
variable {δ ϕ : ℝ}

def contactMatrix (G : Links T ι) (g : Net Z R) (α : R → ι) (i : ι) :=
  entries (D.p₁ G i) (D.p₂ G i) g α i

def spinOp (G : Links T ι) (g : Net Z R) (α : R → ι) (i : ι) (δ ϕ : ℝ) :=
  onFrame (D.piece (G.l i)).positive (D.piece (G.r i)).positive
    (D.piece (G.l i)).left (D.piece (G.r i)).left (D.contactMatrix G g α i) δ ϕ

omit [Fintype T] [Fintype ι] in
theorem exact_exchange (h : Routed D.label G g α)
    (hc : UniformColor (D.p₁ G i) (D.p₂ G i) g α i
      (D.piece (G.l i)).left (D.piece (G.r i)).left δ)
    (ht : UniformPhase (D.p₁ G i) (D.p₂ G i) g α i θ ϕ) :
    ∃ V : Fock (Extras (D.p₁ G i) (D.p₂ G i)) →
      Matrix (Both (D.X₁ G i) (D.X₂ G i)) (Fock Z) ℂ,
      (∀ r, V r * (V r)ᴴ = 1) ∧ (∑ r, (V r)ᴴ * V r = 1) ∧
      D.second G (bundle α g θ) i = ∑ r, corner (V r) (D.spinOp G g α i δ ϕ) := by
  let l := D.piece (G.l i)
  let r := D.piece (G.r i)
  have hp := lt_min l.gap_pos r.gap_pos
  have hh := joined_well (l.lower hp (min_le_left ..)) (r.lower hp (min_le_right ..))
    (D.commuting (G.l i) (G.r i))
  exact reconstruct (D.pair_inj G i) l.positive l.two l.major r.positive r.two r.major
    hc ht (D.covered h i) hh

omit [Fintype T] [Fintype ι] [Fintype Z] in
theorem exchange_pos (h : Routed D.label G g α) (hp : ∀ r, 0 < g.amp r)
    (hr : α r = i) (hx : (D.piece (G.l i)).leftᶜ.card < (D.piece (G.l i)).left.card)
    (hy : (D.piece (G.r i)).leftᶜ.card < (D.piece (G.r i)).left.card) :
    0 < bond (D.piece (G.l i)).positive (D.piece (G.r i)).positive hx hy
      (D.contactMatrix G g α i) :=
  bond_pos _ _ hx hy ((D.covered h i).nonzero hp hr)

end Layout


end Embed

end Exciton
