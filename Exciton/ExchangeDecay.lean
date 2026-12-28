module

public import Exciton.CellControl
public import Exciton.OneWindow

/-! Exponential decay for all fillings strictly within a heterogeneous cell's multiplet range. -/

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

theorem Tiling.high_window (A : Tiling D t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m →
      |h| ≤ ε → 0 ≤ β → β*h^2 ≤ ε →
      let w := repeatCell P N (weights D t h)
      (∀ x y, ‖G (grid w) m U β 0 x y‖ ≤ 27 / 2 ^ distance (cell P N x) (cell P N y)) ∧
      (0 < β → ∀ n ≥ n₀, (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
        ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
          |stiffness w m U β r s| ≤ (3/4:ℝ)^n) := by
  obtain ⟨ε,hε,hg⟩ := A.high hu
  refine ⟨ε,hε,?_⟩
  intro K
  obtain ⟨n₀,h₀⟩ := poly_exponential (coefficient P K (capped P ε)) (Fintype.card ι * 3)
  refine ⟨n₀,?_⟩
  intro N _ hn m h β hm hh hβ hs w
  have hL : ∀ i, 3 ≤ P i * N i := fun i => (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have hc : Torus.Crossing P N w |h| := by
    intro e he
    exact (congrArg abs (Tiling.boundary_amp D t h he)).le
  have hi := hg N hn m h β hh hβ hs hm.1 hm.2
  refine ⟨hi.cluster hL (hm.fits hw) hc,?_⟩
  intro hb n hl hn' hk r s hr ht
  exact (hi.curve hL (hm.fits hw) hc (abs_nonneg _) hh hb (by rwa [sq_abs]) hn' hr ht).trans
    ((decay_bound (hε.le.trans (cap_ge P hε.le)) hk).trans (h₀ n hl))

include P in
theorem sparse_decay (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m →
      |h| ≤ ε → 0 ≤ β → β*h^2 ≤ ε →
      let w := repeatCell P N (sparse P a t h)
      (∀ x y, ‖G (grid w) m U β 0 x y‖ ≤ 27 / 2 ^ distance (cell P N x) (cell P N y)) ∧
      (0 < β → ∀ n ≥ n₀, (∀ i, n ≤ N i) → (∀ i, N i ≤ K*n) →
        ∀ r s : ι → ℝ, (∀ i, |r i| ≤ 1) → (∀ i, |s i| ≤ 1) →
          |stiffness w m U β r s| ≤ (3/4:ℝ)^n) := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).high_window hw he
  simp only [lone_weights hu ht hp a] at hh
  exact hh

end Tile

end Exciton
