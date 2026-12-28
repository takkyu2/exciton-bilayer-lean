module

public import Exciton.CellSplit

/-! Exact full and fixed-sector Hamiltonians with arbitrary edge phases. -/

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

namespace Tiling
variable {D} (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)

private theorem equal_min {X : Type} [Fintype X] [DecidableEq X] {B C : Mat X}
    (h : B.IsHermitian) (k : C.IsHermitian) (e : B = C) : bottom h = bottom k := by
  subst C
  rfl

include A hN

theorem as_forward (h : ℝ) (φ : Bond P N → ℝ) (b : Bool) :
    forward ((stack D N).assemble (loose D N) h) (φ ∘ A.bonds hN) b =
      forward (grid (repeatCell P N (weights D t h))) φ b := by
  let w := repeatCell P N (weights D t h)
  simp only [forward,grid]
  rw [← (A.bonds hN).sum_comp (fun e => weight (w e) (φ e) • hop (tip e) e.1 b)]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,hd,hg⟩ := A.agree hN h i
  rw [hs,hd,hg]
  rfl

theorem as_full (h : ℝ) (φ ψ : Bond P N → ℝ) :
    full ((stack D N).assemble (loose D N) h) U (φ ∘ A.bonds hN) (ψ ∘ A.bonds hN) =
      full (grid (repeatCell P N (weights D t h))) U φ ψ := by
  simp only [full,A.as_forward hN]

theorem as_joint (h : ℝ) (m n : ℕ) :
    jointH ((stack D N).assemble (loose D N) h) m n U =
      jointH (grid (repeatCell P N (weights D t h))) m n U := by
  have he := A.as_full hN h 0 0
  change full _ _ 0 0 = _ at he
  rw [jointH,jointH,he]

theorem as_energy (h : ℝ) (m n : ℕ) :
    jointEnergy ((stack D N).assemble (loose D N) h) m n U =
      jointEnergy (grid (repeatCell P N (weights D t h))) m n U :=
  equal_min _ _ (A.as_joint hN h m n)

theorem as_cost (h : ℝ) (m n r : ℕ) :
    centeredCost ((stack D N).assemble (loose D N) h) m n r U =
      centeredCost (grid (repeatCell P N (weights D t h))) m n r U := by
  simp only [centeredCost,← joint_canonical,A.as_energy hN]

end Tiling


end Tile

end Exciton
