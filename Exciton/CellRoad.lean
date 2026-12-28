module

public import Exciton.CellChecker
public import Exciton.FiniteTrim
public import Exciton.Metric

/-! A volume-independent lower bound on paths in the unbalanced part of a repeated cell. -/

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
variable {β u : ℝ} {a b i : ι} {x y : Box P N}

open Spread

def road (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] (S : Point P → Prop) :
    Net (Box P N) {e : Bond P N // S (within P N e.1) ∧ S (within P N (tip e))} where
  dst r := tip r.val
  src r := r.val.1
  amp _ := 1

omit [Fintype T] in
theorem road_neighbors {S : Point P → Prop} (hs : ∀ z, S z → D.mobile (D.label z))
    (he : nextTo (road P N S) x y)
    (hne : (stack D N).label x ≠ (stack D N).label y) :
    (stack D N).neighbors (loose D N) ((stack D N).label x) ((stack D N).label y) := by
  have hv (z : Box P N) (h : S (within P N z)) :
      (stack D N).mobile ((stack D N).label z) := by
    rw [label]
    exact hs _ h
  obtain ⟨⟨e,h₁,h₂⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := he
  · exact ⟨hv _ h₁,hv _ h₂,⟨e,Ne.symm hne⟩,pair_comm _ _⟩
  exact ⟨hv _ h₂,hv _ h₁,⟨e,hne⟩,rfl⟩

theorem Tiling.road_lower (A : Tiling D t) {S : Point P → Prop}
    (hs : ∀ z, S z → D.mobile (D.label z))
    (hw : (D.first : ℝ) < ω * Fintype.card (Point P)) (hu : 0 < u) (n : ℕ) :
    ∃ B ε : ℝ, ∃ l : ℕ, 0 < B ∧ 0 < ε ∧ ∀ {β h : ℝ}, B ≤ β → β*h^2 = u →
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
      (∀ i, Even (P i * N i)) → l ≤ Fintype.card (Point N) →
    ∀ m : ℕ, ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) →
    ∀ x y : Box P N, (stack D N).label x ≠ (stack D N).label y →
      Walk (road P N S) n x y →
      ε ≤ (G (grid (repeatCell P N (weights D t h))) m U β 0 x y).re := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  obtain ⟨B,ε,hB,hε,hb⟩ := library_path D.piece p (incidenceBound P) (n+1) hu
  refine ⟨B,ε,2*(p*maxIsland D.piece)*(n+1),hB,hε,?_⟩
  intro β h hβ hh N _ hn he hl m h₁ h₂ x y hne hxy
  obtain ⟨s,k,hk,hr⟩ := Layout.Route.project hxy.rev (stack D N).label
    (road_neighbors hs) hne
  rw [← A.as_corr hn]
  exact hb hβ hh Prod.fst (copies D N) (loose D N) m (external D N) (cap D N)
    (fun _ => rfl) ⟨_,A.checkerboard hn he h⟩ (hp N m h₁ h₂)
    (by rw [Fintype.card_prod]; exact hl.trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
    hr (Nat.succ_le_succ hk) x y rfl rfl

end Tile

end Exciton
