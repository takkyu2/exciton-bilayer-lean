module

public import Exciton.Spectator
public import Exciton.PairParity

/-! All hypotheses of the pressure comparison follow from the microscopic component data. -/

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

theorem parts (h : Routed D.label G g α) (θ : R → ℝ) (hd : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) :
    Parts D.total (D.pairH G) (D.pairP G) (bundle α g θ) G.near (2*d) γ b :=
  ⟨D.joint G hg,hg.1,D.total_adj,D.compatible G,D.untouched h θ,D.each G,G.cover,
    G.size hd,D.away h θ,hb,bundle_norm hw θ,D.separator h θ⟩

omit [Fintype ι] [DecidableEq ι] [Fintype T] in
theorem pair_adj (G : Links T ι) (i : ι) : (D.pairH G i).IsHermitian :=
  (D.base _).well.adj.add (D.base _).well.adj

def second (G : Links T ι) (V : ι → Mat (Fock Z)) (i : ι) :=
  -(D.pairP G i * V i * green (D.pair_adj G i) * V i * D.pairP G i)

def reducedZ (G : Links T ι) (V : ι → Mat (Fock Z)) (m : ℕ) (β t c : ℝ) :=
  sumHeat β (corner (slot m) (c • D.total + t^2 • ∑ i, D.second G V i))

omit [DecidableEq T] in
theorem keep_total (m : ℕ) : Commute D.total (numberBlock Z m) :=
  Commute.sum_left _ _ _ fun a _ => keep_piece m (D.piece a).p _ _

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem keep_pair (G : Links T ι) (m : ℕ) (i : ι) : Commute (D.pairH G i) (numberBlock Z m) :=
  (keep_piece m (D.piece (G.l i)).p _ _).add_left (keep_piece m (D.piece (G.r i)).p _ _)

theorem compare (h : Routed D.label G g α) (θ : R → ℝ) (hd : G.Degree d)
    (hg : D.uniform γ) (hb : 0 ≤ b) (hw : Bound α g b) (m : ℕ)
    (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*↑(2*d)*|t| ≤ 1/2) (he : 0 ≤ β) :
    let Z₀ := sumHeat β (corner (slot m) (D.total + t • ∑ i, bundle α g θ i))
    let Z₁ := D.reducedZ G (bundle α g θ) m β t
    let r := β * (Fintype.card ι * remainder b γ (2*d) t)
    let η := fraction b γ d (2*d) t
    Real.exp (-r) * Z₁ (1+η) ≤ Z₀ ∧ Z₀ ≤ Real.exp r * Z₁ (1-η) :=
  (D.parts h θ hd hg hb hw).thermal (slot_unit m) (D.keep_total m) (D.keep_pair G m)
    (keep_bundle m α g θ) (bundle_adj α g θ) (D.cost hd) ht hr he

end Layout


end Embed

end Exciton
