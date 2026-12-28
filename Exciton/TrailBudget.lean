module

public import Exciton.TrailFactor
public import Exciton.TrailTransfer

/-! Bilinear bound for the extension of one angular term. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

theorem transfer_flat (he : 0 ≤ ε) (hw : SmallPiece distance i k ε W) :
    FlatBound (transfer W i k) (budget ε i k) := by
  intro A e f u v _ _
  let X := chart i k (Pi.single e u)
  let Y := chart i k (Pi.single f v)
  have ht := hw.flat.bilinear (chart i k A) X Y
  have hr : (∑ x, ∑ y, ε*(1/16:ℝ)^k * |X x| * |Y y|) =
      ε*(1/16:ℝ)^k * (∑ x, |X x|) * ∑ y, |Y y| := by
    simp only [mul_sum,sum_mul]
    exact sum_comm
  rw [hr] at ht
  simp only [Knots.diff,transfer,chart_add]
  refine ht.trans (le_trans ?_ (price he i k e f u v))
  have ha : 0 ≤ ε*(1/16:ℝ)^k * ∑ x, |X x| := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (chart_sum i k e u) (by positivity))
    (chart_sum i k f v) (by positivity) (ha.trans
      (mul_le_mul_of_nonneg_left (chart_sum i k e u) (by positivity)))

theorem half_le (m : ℕ) : ∑ k ∈ range (m+1), (1/2:ℝ)^k ≤ 2 := by
  have ht := geom_sum_mul (1/2:ℝ) (m+1)
  linarith [show 0 ≤ (1/2:ℝ)^(m+1) by positivity]

def toll (ε : ℝ) (e f : Edge N) := 16*ε*(volume ι)^3*fall e.1 f.1

theorem sum_budget (he : 0 ≤ ε) (m : ℕ) (e f : Edge N) :
    ∑ i, ∑ k ∈ range (m+1), budget ε i k e f ≤ toll ε e f := by
  simp only [budget,← mul_sum,← sum_mul]
  have hh := mul_le_mul (show ∑ i, fall e.1 i ≤ volume ι from geometric e.1) (half_le m)
    (by positivity) (show 0 ≤ volume ι from volume_nn ι)
  have hp := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (show 0 ≤ 8*ε*(volume ι)^2 by positivity) (fall_nn e.1 f.1))
  change _ ≤ 16*ε*volume ι ^ 3*fall e.1 f.1
  convert hp using 1 <;> ring

end Trails

end Torus

end Exciton
