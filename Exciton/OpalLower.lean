module

public import Exciton.OpalLantern

/-! Uniform amplitude bounds at every background, including nonvanishing. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable [FiniteDimensional ℝ E]

variable (e : Lantern W P l α τ f g H D)
include e

theorem Lantern.lower_bound (hu : Beam W P U α τ) (hk : ∀ x, K ≤ ‖U x‖) (x : E) :
    (1-324*τ^2)*K ≤ ‖glint l f U x‖ := by
  have hc := beam_small e.tiny e.low
  exact (mul_le_mul_of_nonneg_left ((e.mean x).lower hu.tone.quiet hk) (by linarith only [hc])).trans
    (hu.spread e.toTray e.toCrest x).1

theorem Lantern.positive (hu : Beam W P U α τ) (hk : 0 < K) (hh : ∀ x, K ≤ ‖U x‖) (x : E) :
    glint l f U x ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (by linarith only [beam_small e.tiny e.low]) hk).trans_le
    (e.lower_bound hu hh x))

theorem Lantern.rms (hu : Beam W P U α τ) (x : E) :
    Glaze.rms (survey l f x) U ≤ (1+1/1000000000)*‖glint l f U x‖ :=
  (hu.spread e.toTray e.toCrest x).2.trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (beam_small e.tiny e.low) _) (norm_nonneg _))

omit e [FiniteDimensional ℝ E] in
theorem beam_cost (ht : 0 ≤ τ) (hs : τ ≤ 1/1000000) :
    1 ≤ (1+1/1000000000)*(1-324*τ^2) := by
  linarith only [beam_small ht hs]

end Exciton.Glaze
