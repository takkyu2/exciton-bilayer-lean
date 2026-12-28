module

public import Exciton.Unaffected

/-! Real partition stability on all repeated cells at the exchange scale. -/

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

open Weak Expansion
variable {β b x ω : ℝ} {f f' : Bond P N → ℝ}

theorem stability (A : Tiling D t) (hw : (D.first : ℝ) < ω * Fintype.card (Point P))
    (hb : 1 ≤ b) (hx : 0 < x) :
    ∃ W ε : ℝ, 0 < W ∧ 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), |h| ≤ ε → W ≤ β → β*h^2 ≤ ε →
      ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) →
      Flexible (grid (repeatCell P N (weights D t h))) (face P N) m U β b x := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  let d := incidenceBound P
  let γ := thresholdOf D.piece
  let K := maxIsland D.piece
  have hg : 0 < γ := threshold_pos D.piece
  have hb' : 0 ≤ 4*(d:ℝ)*b := mul_nonneg (by positivity) (by linarith)
  obtain ⟨ε,hε,he⟩ := Layout.choose_brief p K d hg hb' hx
  refine ⟨max 1 (Layout.winter p K γ),ε,lt_max_of_lt_left zero_lt_one,hε,?_⟩
  intro N _ hn m h β hh hβ ht hl hr f f' hf hf' e _ he'
  have hc := external D N
  have hd := cap D N
  rw [← A.alter_mass hn,← A.alter_mass hn]
  exact (stack D N).small_change (g := alter D N f) (g' := alter D N f')
    hc.all hc.all (hc.cap hd) hb'
    (alter_bound D hb hf) (alter_bound D hb hf')
    (repeat_uniform D.piece Prod.fst (copies D N)) (repeat_size D.piece Prod.fst (copies D N))
    (he h β hh (zero_lt_one.trans_le (le_of_max_le_left hβ)) (le_of_max_le_right hβ) ht)
    (hp N m hl hr) (unaltered D he')

end Tiling

end Tile

end Exciton
