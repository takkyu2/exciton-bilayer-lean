module

public import Exciton.SiteUnit
public import Exciton.JointUnits

/-! One common set of matrix units represents all quadratic contacts simultaneously. -/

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
variable {c : T}

def spinMatrix (G : Links T ι) (g : Net Z R) (α : R → ι) (i : ι) (δ ϕ : ℝ) :
    Mat (D.Spin (G.l i) × D.Spin (G.r i)) :=
  phasedLaw (D.piece (G.l i)).positive (D.piece (G.r i)).positive (D.piece (G.l i)).left
    (D.piece (G.r i)).left (D.contactMatrix G g α i) δ (phase ϕ)

def joinOp (a c : T) (V : Mat (D.Spin a × D.Spin c)) :=
  ∑ i, ∑ j, V i j • (D.unit a i.1 j.1 * D.unit c i.2 j.2)

omit [Fintype T] [Fintype ι] in
theorem site_form (h : Routed D.label G g α) {δ ϕ : ℝ}
    (hc : UniformColor (D.p₁ G i) (D.p₂ G i) g α i
      (D.piece (G.l i)).left (D.piece (G.r i)).left δ)
    (ht : UniformPhase (D.p₁ G i) (D.p₂ G i) g α i θ ϕ) :
    D.second G (bundle α g θ) i =
      D.joinOp (G.l i) (G.r i) (D.spinMatrix G g α i δ ϕ) := by
  let l := D.piece (G.l i)
  let r := D.piece (G.r i)
  have hp := lt_min l.gap_pos r.gap_pos
  have hh := joined_well (l.lower hp (min_le_left ..)) (r.lower hp (min_le_right ..))
    (D.commuting (G.l i) (G.r i))
  exact joint_form l.injective r.injective (D.pair_inj G i)
    l.positive l.two l.major r.positive r.two r.major hc ht (D.covered h i) hh

end Layout


end Embed

end Exciton
