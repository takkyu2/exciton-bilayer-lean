module

public import Exciton.CellHamiltonian
public import Exciton.CellRoom

/-! The charge gap on all repetitions of one fixed motif, without a shape restriction. -/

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

theorem Tiling.gap (A : Tiling D t)
    (hw : (D.first : ℝ) < ω * Fintype.card (Point P)) :
    ∃ ν ε : ℝ, 0 < ν ∧ 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h : ℝ), |h| ≤ ε →
      ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) →
      let B := grid (repeatCell P N (weights D t h))
      let V := Fintype.card (Box P N)
      (∀ n r, n ≤ V → r ≤ V →
        2*ν*|(n:ℝ)-r| - ν*(|(n:ℝ)-m| + |(r:ℝ)-m|) ≤ centeredCost B m n r U) ∧
      (∀ n r, n ≤ V → r ≤ V → OneParticle m n r → ν ≤ centeredCost B m n r U) ∧
      (∀ n r k l, n ≤ V → r ≤ V → k ≤ V → l ≤ V →
        OneParticle m n r → OneParticle m k l → r+1 = n → k+1 = l →
        2*ν ≤ jointEnergy B n r U + jointEnergy B k l U - 2*groundEnergy B m U 0 0) := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  obtain ⟨ν,ε,hν,hε,hg⟩ := uniform_gap D.piece p (incidenceBound P)
  refine ⟨ν,ε,hν,hε,?_⟩
  intro N _ hn m h hh hl hr
  have H := hg Prod.fst (copies D N) (loose D N) h m (external D N) (cap D N)
    (fun _ => by simp [loose]) hh (hp N m hl hr)
  rw [show repeatAt D.piece Prod.fst (copies D N) = stack D N from rfl] at H
  dsimp only at H ⊢
  simp only [A.as_cost hn,← joint_canonical,A.as_energy hn] at H ⊢
  exact H


end Tile

end Exciton
