module

public import Exciton.CellStability
public import Exciton.CapCurve

/-! The inverse temperature may reach a fixed multiple of the inverse squared hopping. -/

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

theorem high (A : Tiling D t) (hw : (D.first : ℝ) < ω * Fintype.card (Point P)) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (N : ι → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) →
    ∀ (m : ℕ) (h β : ℝ), |h| ≤ ε → 0 ≤ β → β*h^2 ≤ ε →
      ω * Fintype.card (Box P N) ≤ (m : ℝ) →
      (m : ℝ) ≤ (1-ω) * Fintype.card (Box P N) →
      HighSide P N (repeatCell P N (weights D t h)) m U β |h| := by
  let d := 2*incidenceBound P
  obtain ⟨W,ε,hW,hε,hc⟩ := A.stability hw (radius_gt d).le (cost_pos d)
  refine ⟨min ε (allowance d / (12*W)),lt_min hε
    (div_pos (allowance_pos _) (by positivity)),?_⟩
  intro N _ hn m h β hh hβ ht hl hr
  rcases le_total W β with he|he
  · exact Or.inr (hc N hn m h β (le_of_le_min_left hh) he (le_of_le_min_left ht) hl hr)
  left
  rw [allowed,abs_of_nonneg hβ]
  have hv := (le_div_iff₀ (by positivity : 0 < 12 * W)).mp (le_of_le_min_right hh)
  rw [mul_comm] at hv
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
    (abs_nonneg _)) hv

end Tiling

end Tile

end Exciton
