module

public import Exciton.CellPhase
public import Exciton.WindingRow
public import Exciton.ColorLocal

/-! Every weak edge between two fixed copies has the same antisymmetric twist, including inactive contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

variable {D} {ω : ℝ}

def straight (P : ι → ℕ) (r : ι → ℝ) (x y : Point N) :=
  ∑ i : ι, if tip (x,i) = y then (P i:ℝ)*r i else 0

def orientedPhase (P : ι → ℕ) (r : ι → ℝ) (x y : Point N) :=
  straight P r x y - straight P r y x

omit [∀ (i : ι), NeZero (P i)] [∀ (i : ι), NeZero (N i)] in
theorem at_tip (hN : ∀ i, 3 ≤ N i) (r : ι → ℝ) (x : Point N) (i : ι) :
    orientedPhase P r (tip (x,i)) x = -((P i:ℝ)*r i) := by
  unfold orientedPhase straight
  rw [sum_eq_zero,zero_sub,sum_eq_single i]
  · simp
  · intro j _ hj
    rw [ite_eq_right]
    exact fun he => hj (Prod.mk.inj (Winding.separate hN he rfl)).2
  · simp
  intro j _
  rw [ite_eq_right (Winding.no_reverse hN (d:=(tip (x,i),j)) (e:=(x,i)) rfl)]

theorem phase_at_bond (hN : ∀ i, 3 ≤ N i) (r : ι → ℝ) (e : Bond P N) :
    cellPhase P N r e = orientedPhase P r (cell P N e.1) (cell P N (tip e)) := by
  obtain ⟨x,i⟩ := e
  simp only [cellPhase,cell_tip]
  split
  · rw [show orientedPhase P r (cell P N x) (tip (cell P N x,i)) =
      -orientedPhase P r (tip (cell P N x,i)) (cell P N x) from (neg_sub _ _).symm,
      at_tip hN,neg_neg]
  simp [orientedPhase]

omit [Fintype T] in
theorem uniform_steps (D : Layout T (Point P) U) (hN : ∀ i, 3 ≤ N i)
    {J : Type} [Fintype J] [DecidableEq J] (G : Links (T × Point N) J)
    (α : Light D N → J) (r : ι → ℝ) (i : J) :
    UniformPhase ((stack D N).p₁ G i) ((stack D N).p₂ G i) (loose D N) α i
      (fun e => cellPhase P N r e.val) (orientedPhase P r (G.r i).2 (G.l i).2) := by
  have hs (a : T × Point N) (x : ((stack D N).piece a).X) :
      cell P N (((stack D N).piece a).p x) = a.2 :=
    (address D N a.1 a.2 x).2
  intro e _ x y
  dsimp only
  rw [phase_at_bond hN]
  constructor
  · intro he hf
    change tip e.val = ((stack D N).piece (G.l i)).p x at he
    change e.val.1 = ((stack D N).piece (G.r i)).p y at hf
    rw [he,hf,hs,hs]
  intro he hf
  change tip e.val = ((stack D N).piece (G.r i)).p y at he
  change e.val.1 = ((stack D N).piece (G.l i)).p x at hf
  rw [he,hf,hs,hs]
  exact (neg_sub _ _).symm

end Tile

end Exciton
