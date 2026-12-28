module

public import Exciton.AllUpper

/-! Simultaneous comparison of both responses, with the physical weak-hopping scale, at all temperatures. -/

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


open Filter Topology

def BothBounds {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → ℕ)
    [∀ i, NeZero (P i)] (V : ℝ → Edge P → ℝ) (U ω : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, r ≠ 0 → (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (V h)
      let S := fun i => P i * N i
      ∃ hH : ∀ A B, (H (grid w) m U A B).IsHermitian,
      let E := fun A B => sInf (Set.range (hH A B).eigenvalues)
      let F := fun s (t : ℝ) => E (t • seam S (angle S r)) (t • seam S (angle S s))
      let c := fun s => deriv (deriv (F s)) 0 / (Fintype.card (Box P N):ℝ)
      (∀ s, s = r ∨ s = -r →
        DifferentiableAt ℝ (F s) 0 ∧ DifferentiableAt ℝ (deriv (F s)) 0 ∧
        Tendsto (fun β => stiffness w m U β r s) atTop (𝓝 (c s))) ∧
      |c r| ≤ (3/4:ℝ)^n ∧ c r < c (-r) ∧ c (-r) ≤ C*h^2 ∧
      ∀ β : ℝ, 0 < β →
        |stiffness w m U β r r| ≤ (3/4:ℝ)^n ∧
        stiffness w m U β r r < stiffness w m U β r (-r) ∧
        stiffness w m U β r (-r) ≤ max ((3/4:ℝ)^n) (C*h^2)

theorem Interior.strict {V m : ℕ} (h : Interior ω V m) (hw : 0 < ω) (hV : 0 < V) :
    0 < m ∧ m < V := by
  have hv : 0 < ω * V := by positivity
  have hl : 0 < (m:ℝ) := hv.trans_le h.1
  have hr : (m:ℝ) < V := by linarith [h.2]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩

theorem Tiling.both_bounds (A : Tiling D t) (hU : 0 < U) (ht : 0 < t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    BothBounds P (weights D t) U ω := by
  obtain ⟨δ,C,hδ,hC,hc⟩ := A.uniform_upper hU ht hw hu
  obtain ⟨ε,hε,he⟩ := A.total_all hw hu
  obtain ⟨η,hη,hg⟩ := A.total_ground hU ht hw hu
  refine ⟨min δ (min ε η),C,lt_min hδ (lt_min hε hη),hC,?_⟩
  intro K
  obtain ⟨a,ha⟩ := hc K
  obtain ⟨b,hb⟩ := he K
  obtain ⟨c,hc'⟩ := hg K
  refine ⟨1+a+b+c,?_⟩
  intro n hn N _ hN hk m h hi hh he r hr ht' w S
  have hn3 (i) : 3 ≤ P i*N i := by
    have hz : 3 ≤ N i := by have := hN i; omega
    exact hz.trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have hp (e) : 0 < w e := by
    unfold w repeatCell weights
    split <;> assumption
  obtain ⟨hm,hv⟩ := hi.strict hw Fintype.card_pos
  obtain ⟨h₁,h₂,h₃⟩ := ha n (by omega) N hN hk m h hi hh (le_of_le_min_left he) r ht'
  obtain ⟨h₄,h₅,_⟩ := hc' n (by omega) N hN hk m h hi hh
    (le_of_le_min_right (le_of_le_min_right he)) r ht'
  refine ⟨fun A B => H_hermitian (grid w) m U A B,?_⟩
  intro E F cf
  refine ⟨fun s _ => by
      obtain ⟨⟨h₆,h₇⟩,h₈⟩ := EdgeLimit.torus_limit hn3 hp hv.le hU r s
      exact ⟨h₆,h₇,h₈⟩,
    h₅,Winding.strict_ground hn3 hp hm hv hU hr,h₂,?_⟩
  intro β hβ
  exact ⟨hb n (by omega) N hN hk m h β hi
    ((abs_of_pos hh).trans_le (le_of_le_min_left (le_of_le_min_right he))) hβ r ht',
    Winding.strict_response hn3 hp hm hv hU hβ hr,h₃ β hβ⟩

end Tile

end Exciton
