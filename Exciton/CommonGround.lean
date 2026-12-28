module

public import Exciton.GridCooling
public import Exciton.CommonAll

/-! Zero-temperature total stiffness of the periodic island arrays. -/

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

open Filter Topology
variable {D} {ω : ℝ}

theorem Tiling.total_ground (A : Tiling D t) (hU : 0 < U) (ht : 0 < t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (weights D t h)
      regularTwist w m U r r ∧ |groundStiffness w m U r r| ≤ (3/4:ℝ)^n ∧
      -(3/4:ℝ)^n ≤ groundStiffness w m U r (-r) := by
  obtain ⟨ε,hε,he⟩ := A.total_all hw hu
  refine ⟨ε,hε,fun K => ?_⟩
  obtain ⟨n₀,hn₀⟩ := he K
  refine ⟨max 1 n₀,?_⟩
  intro n hn N _ hN hk m h hm hh hh' r hr
  let w := repeatCell P N (weights D t h)
  have hS (i) : 3 ≤ P i * N i := by
    have h₁ : 3 ≤ N i := by have := hN i; omega
    exact h₁.trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have hp (e) : 0 < w e := by
    unfold w repeatCell weights
    split <;> assumption
  have hl := EdgeLimit.torus_limit hS hp (hm.fits hw) hU r r
  have ht' : |groundStiffness w m U r r| ≤ (3/4:ℝ)^n := by
    apply le_of_tendsto hl.2.abs
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact hn₀ n (by omega) N hN hk m h β hm ((abs_of_pos hh).le.trans hh') hb r hr
  exact ⟨hl.1,ht',(abs_le.mp ht').1.trans (EdgeLimit.energy_order hS hp (hm.fits hw) hU r)⟩

include P in
theorem sparse_ground (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i) (a : ι)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (sparse P a t h)
      regularTwist w m U r r ∧ |groundStiffness w m U r r| ≤ (3/4:ℝ)^n ∧
      -(3/4:ℝ)^n ≤ groundStiffness w m U r (-r) := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).total_ground hu ht hw he
  simp only [lone_weights hu ht hp a] at hh
  exact hh

end Tile

end Exciton
