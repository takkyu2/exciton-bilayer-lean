module

public import Exciton.OpalPoincare

/-! Convert a small centered second moment into a bound with unit leading coefficient. -/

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

theorem small_spread {A B C t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (he : C^2 = A^2-B^2)
    (hc : 0 ≤ C) (hd : C ≤ 2*t*A) (ht : t ≤ 1/4) :
    (1-4*t^2)*A ≤ B ∧ A ≤ (1+8*t^2)*B := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact ⟨hb,by positivity⟩
  have h₁ := pow_le_pow_left₀ hc hd 2
  have hu := mul_le_mul_of_nonneg_right ht ha
  have hv := pow_le_pow_left₀ hc (show C ≤ A/2 by linarith only [hu,hd]) 2
  have h₂ : A ≤ 2*B :=
    le_of_sq_le_sq (by linarith only [he,hv,sq_nonneg B]) (by positivity)
  have hw : B ≤ A := le_of_sq_le_sq (by linarith only [he,sq_nonneg C]) ha
  have h₃ : A ≤ B+4*t^2*A := by
    apply le_of_mul_le_mul_left _ h
    linarith only [he,h₁,mul_le_mul_of_nonneg_right hw hb]
  constructor
  · linarith only [h₃]
  linarith only [h₃,mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)]

variable (h₀ : Mean φ)
include h₀

theorem Mean.spread (hu : Quiet U) (ht : t ≤ 1/4)
    (he : rms φ (centre φ U) ≤ 2*t*rms φ U) :
    (1-4*t^2)*rms φ U ≤ ‖tint φ U‖ ∧ rms φ U ≤ (1+8*t^2)*‖tint φ U‖ :=
  small_spread (rms_nn ..) (norm_nonneg _) (h₀.variance hu) (rms_nn ..) he ht

theorem Mean.lower (hu : Quiet U) (hv : ∀ x, K ≤ ‖U x‖) : K ≤ rms φ U :=
  (h₀.fixed K).symm.le.trans
    ((h₀.mono (Quiet.fixed _) hu.length hv).trans (h₀.rms_norm hu))

theorem Mean.upper (hu : Quiet U) (hv : ∀ x, ‖U x‖ ≤ K) : ‖tint φ U‖ ≤ K :=
  (h₀.tint_norm hu).trans ((h₀.mono hu.length (Quiet.fixed _) hv).trans_eq (h₀.fixed _))

end Exciton.Glaze
