module

public import Exciton.TrailBudget
public import Exciton.TrailSum

/-! A periodic extension from gradients to arbitrary real bond fields. -/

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

structure Extends (ε : ℝ) (W : (Point N → ℝ) → ℝ) (H : (Edge N → ℝ) → ℝ) : Prop where
  exact_on : ∀ t, H (slope t) = W t
  shift : ∀ A e, H (A+Pi.single e (2*Real.pi)) = H A
  regular : FlatBound H (toll ε)

theorem lift_series (he : 0 ≤ ε) (hw : LocalSeries (I:=Point N) distance ε W) :
    ∃ H, Extends ε W H := by
  obtain ⟨m,B,hb,hh⟩ := hw
  let D := fun i k => transfer (B i k) i k
  let H := fun A => W 0 + ∑ i, ∑ k ∈ range (m+1), D i k A
  refine ⟨H,?_,?_,?_⟩
  · intro t
    unfold H D
    simp_rw [fun i k => transfer_slope (hb i k) t]
    exact (hh t).symm
  · intro A e
    unfold H D
    simp_rw [fun i k => transfer_shift (hb i k) A e]
  have hf (i : Point N) (k : ℕ) : FlatBound (D i k) (budget ε i k) :=
    transfer_flat he (hb i k)
  have hg (i : Point N) := FlatBound.sum (range (m+1)) (hf i)
  exact ((FlatBound.sum univ hg).bound (sum_budget he m)).const_add _

end Trails

end Torus

end Exciton
