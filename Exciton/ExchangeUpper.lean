module

public import Exciton.PowerCost
public import Exciton.Rigidity

/-! Exchange-scale bounds for the explicit dimer-plus-singletons cell. -/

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


variable {ω : ℝ}

include P in
theorem sparse_rigidity (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ε W C : ℝ, 0 < ε ∧ 0 < W ∧ 0 ≤ C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (sparse P a t h)
      (∀ β ≥ W, stiffness w m U β r (-r) ≤ C * (1/β + h^2)) ∧
      regularTwist w m U r (-r) ∧ groundStiffness w m U r (-r) ≤ C * h^2 := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).rigidity hu ht hw he
  simp only [lone_weights hu ht hp a] at hh
  exact hh

include P in
theorem sparse_power (hi : Fintype.card ι = 2) (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m → |h| ≤ ε → 0 ≤ β →
    ∀ x y, ‖G (grid (repeatCell P N (sparse P a t h))) m U β 0 x y‖ ≤
      (1+(distance (cell P N x) (cell P N y):ℝ)) ^ (-(1 / (128 * (1+C*(1+β*h^2))))) := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).power_cost hi hw he
  simp only [lone_weights hu ht hp a] at hh
  exact hh

end Tile

end Exciton
