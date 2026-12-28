module

public import Exciton.TrailRead

/-! Local pullback to bonds preserves periods and is exact on gradients. -/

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

def transfer (W : (Point N → ℝ) → ℝ) (i : Point N) (k : ℕ) (A : Edge N → ℝ) :=
  W (chart i k A)

theorem transfer_slope (hw : SmallPiece distance i k ε W) (t : Point N → ℝ) :
    transfer W i k (slope t) = W t := by
  refine Eq.trans ?_ (hw.rigid t (-(t i)))
  apply hw.near
  intro j hj
  rw [chart,ite_eq_left hj,(read_integral i j).on_slope,Pi.add_apply,sub_eq_add_neg]

theorem transfer_shift (hw : SmallPiece distance i k ε W) (A : Edge N → ℝ) (e : Edge N) :
    transfer W i k (A+Pi.single e (2*Real.pi)) = transfer W i k A := by
  let Y := chart i k (Pi.single e (2*Real.pi))
  let X := chart i k A
  let Z := fun j => X j + if Y j = 2*Real.pi then 2*Real.pi else 0
  rw [transfer,chart_add,transfer]
  change W (X+Y) = W X
  have ht : 0 < 2*Real.pi := by positivity
  refine Eq.trans (hw.cycle Z (X+Y) ?_).symm (hw.cycle Z X ?_)
  · intro j
    have hh : Y j = 0 ∨ Y j = 2*Real.pi ∨ Y j = -(2*Real.pi) :=
      (chart_step i k e (2*Real.pi) j).imp id (fun h => h.2.2)
    simp only [Pi.add_apply,Z]
    split <;> rcases hh with h|h|h <;> first | contradiction | left; linarith | right; linarith
  intro j
  unfold Z
  split <;> simp

theorem transfer_bound (hw : SmallPiece distance i k ε W) (A : Edge N → ℝ) :
    |transfer W i k A| ≤ ε*(1/16:ℝ)^k :=
  hw.small _

end Trails

end Torus

end Exciton
