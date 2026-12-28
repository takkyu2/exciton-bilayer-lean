module

public import Exciton.SeamPull
public import Exciton.CounterUpper

/-! Common volume-independent amplitude and temperature thresholds for a tile. -/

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


variable {ω β γ b : ℝ} {K d : ℕ}
open Layout

abbrev Admissible (N : ι → ℕ) [∀ i, NeZero (N i)] (m p K d : ℕ) (γ b β h : ℝ) :=
  (stack D N).Budget (external D N).graph (Embed.group (stack D N).label (loose D N)) (loose D N) m p K d γ b β h

theorem can_vary (hw : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ (p K d : ℕ) (γ b W ε : ℝ), 0 < W ∧ 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)] (m : ℕ) (h β : ℝ), |h| ≤ ε → W ≤ β →
    Interior ω (Fintype.card (Box P N)) m → Admissible D N m p K d γ b β h := by
  have : Nonempty T := ⟨D.label 0⟩
  obtain ⟨p,hp⟩ := room D hw
  let d := incidenceBound P
  let γ := thresholdOf D.piece
  let K := maxIsland D.piece
  let b := 4*(d:ℝ)
  have hg : 0 < γ := threshold_pos D.piece
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨p,K,d,γ,b,1+winter p K γ,weakRadius p K γ (3*b) d,
    by unfold winter; positivity,weakRadius_pos _ _ hg (by positivity) _,?_⟩
  intro N _ m h β hh hβ hm
  have hc := external D N
  have hd := cap D N
  exact ⟨hc.all,hc.cap hd,hb,hc.scale hd (fun r => by simp [loose]),
    repeat_uniform D.piece Prod.fst (copies D N),repeat_size D.piece Prod.fst (copies D N),
    (show 0 < 1+winter p K γ by unfold winter; positivity).trans_le hβ,hh,
    le_trans (le_add_of_nonneg_left zero_le_one) hβ,hp N m hm.1 hm.2⟩


end Tile

end Exciton
