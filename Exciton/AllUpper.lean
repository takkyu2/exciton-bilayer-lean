module

public import Exciton.Rigidity
public import Exciton.StrictGround

/-! A uniform all-temperature counterflow upper bound, including the full crossover region. -/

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

theorem Tiling.uniform_upper (A : Tiling D t) (hU : 0 < U) (ht : 0 < t) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ K : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 2*n+1 ≤ N i) → (∀ i, N i ≤ K*n) →
    ∀ (m : ℕ) (h : ℝ), Interior ω (Fintype.card (Box P N)) m → 0 < h → h ≤ ε →
    ∀ r : ι → ℝ, (∀ i, |r i| ≤ 1) →
      let w := repeatCell P N (weights D t h)
      regularTwist w m U r (-r) ∧ groundStiffness w m U r (-r) ≤ C*h^2 ∧
      ∀ β : ℝ, 0 < β → stiffness w m U β r (-r) ≤ max ((3/4:ℝ)^n) (C*h^2) := by
  obtain ⟨δ,W,C,hδ,hW,hC,hc⟩ := A.rigidity hU ht hw hu
  obtain ⟨η,hη,he⟩ := A.high_window hw hu
  let M := 1+C*(1/η+1)
  have hm : C ≤ M := by
    unfold M
    linarith [show 0 ≤ C*(1/η) by positivity]
  have hM : 0 < M := by unfold M; positivity
  refine ⟨min δ (min η (Real.sqrt (η/W))),M,lt_min hδ (lt_min hη (by positivity)),hM,?_⟩
  intro K
  obtain ⟨n₀,h₀⟩ := he K
  refine ⟨max 1 n₀,?_⟩
  intro n hn N _ hN hk m h hi hh hi' r hr w
  have hn3 (i) : 3 ≤ N i := by have := hN i; omega
  obtain ⟨hb,ht',hg⟩ := hc N hn3 m h hi hh (le_of_le_min_left hi') r hr
  refine ⟨ht',hg.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),?_⟩
  intro β hβ
  rcases le_or_gt (β*h^2) η with hs|hs
  · exact le_max_of_le_left ((abs_le.mp ((h₀ N hn3 m h β hi
      ((abs_of_pos hh).trans_le (le_of_le_min_left (le_of_le_min_right hi'))) hβ.le hs).2
      hβ n (by omega) (fun i => by have := hN i; omega) hk r (-r) hr
      (fun i => by simpa using hr i))).2)
  have hx : h^2 ≤ η/W := by
    have hy := pow_le_pow_left₀ hh.le (le_of_le_min_right (le_of_le_min_right hi')) 2
    rwa [Real.sq_sqrt (by positivity)] at hy
  have hz : W ≤ β := by
    apply le_of_mul_le_mul_right _ (show 0 < h^2 by positivity)
    linarith [(le_div_iff₀ hW).mp hx]
  have hiβ : 1/β ≤ 1/η * h^2 := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hβ hη]
    linarith
  apply le_max_of_le_right
  apply (hb β hz).trans
  unfold M
  linarith [mul_le_mul_of_nonneg_left hiβ hC,sq_nonneg h]

end Tile

end Exciton
