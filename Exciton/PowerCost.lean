module

public import Exciton.FeeChoice
public import Exciton.TileDirichlet

/-! Uniform two-dimensional decay with exponent controlled by the exchange scale. -/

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

theorem relax {s t : ℕ} {a b : ℝ} (hs : s ≤ t) (ha : 0 ≤ a) (hab : a ≤ b) :
    (1+(t:ℝ)) ^ (-(1 / (128 * (1+a)))) ≤
      (1+(s:ℝ)) ^ (-(1 / (128 * (1+b)))) := by
  have hb := ha.trans hab
  refine (Real.rpow_le_rpow_of_nonpos (by positivity)
    (show 1+(s:ℝ) ≤ 1+(t:ℝ) from by gcongr) (by exact neg_nonpos.mpr (by positivity))).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by simp)
  gcongr

open Layout

theorem Tiling.power_cost (A : Tiling D t) (hi : Fintype.card ι = 2) (hw : 0 < ω)
    (hu : (D.first:ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), Interior ω (Fintype.card (Box P N)) m → |h| ≤ ε → 0 ≤ β →
    ∀ x y, ‖G (grid (repeatCell P N (weights D t h))) m U β 0 x y‖ ≤
      (1+(distance (cell P N x) (cell P N y):ℝ)) ^ (-(1 / (128 * (1+C*(1+β*h^2))))) := by
  obtain ⟨p,K,d,γ,b,W,ε,hW,hε,hq⟩ := can_vary D hu
  let L := ceiling p K d γ b * Fintype.card (Point P)
  let M := |t|+ε
  let C := max L (W*M)
  have hL : 0 < L := mul_pos (ceiling_pos ..) (by positivity)
  have hc : L ≤ C := le_max_left ..
  refine ⟨ε,C,hε,hL.trans_le hc,?_⟩
  intro N _ hn m h β hm hh hb x y
  by_cases hβ : W ≤ β
  · have q := hq N m h β hh hβ hm
    obtain ⟨v,hv,hv'⟩ := fee_choice hi (show 0 ≤ L * (1+β*h^2) from by positivity)
      (cell P N x) (cell P N y)
    exact (A.cell_dirichlet hn q x y v hv).trans (hv'.trans
      (relax le_rfl (by positivity) (mul_le_mul_of_nonneg_right hc (by positivity))))
  have hS (i) : 3 ≤ P i * N i := (hn i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have hM : 0 ≤ M := by unfold M; positivity
  have he (e) : |repeatCell P N (weights D t h) e| ≤ M := by
    unfold repeatCell weights M
    split
    · exact le_add_of_nonneg_right hε.le
    exact hh.trans (le_add_of_nonneg_left (abs_nonneg _))
  refine (algebraic hi hS _ hM he (hm.fits hw) U hb 0 x y).trans
    (relax (Spread.cell_le x y) (by positivity) ?_)
  exact (mul_le_mul_of_nonneg_right (le_of_not_ge hβ) hM).trans ((le_max_right ..).trans
    (le_mul_of_one_le_right (hL.le.trans hc) (le_add_of_nonneg_right (by positivity))))


end Tile

end Exciton
