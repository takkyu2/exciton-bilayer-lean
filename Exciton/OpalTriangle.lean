module

public import Exciton.OpalVariance

/-! Useful bounds on scales, sums and pointwise comparisons of second moments. -/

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

variable (h₀ : Mean φ)
include h₀

theorem Mean.rms_mono (hu : Quiet U) (hv : Quiet V) (he : ∀ x, ‖U x‖ ≤ ‖V x‖) :
    rms φ U ≤ rms φ V := by
  refine le_of_sq_le_sq ?_ (rms_nn ..)
  rw [h₀.rms_sq hu,h₀.rms_sq hv]
  exact h₀.mono hu.length.square hv.length.square
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (he x) _)

theorem Mean.rms_mul (hu : Quiet U) (q : ℂ) :
    rms φ (fun x => q * U x) = ‖q‖ * rms φ U := by
  apply (sq_eq_sq₀ (rms_nn ..) (mul_nonneg (norm_nonneg _) (rms_nn ..))).mp
  rw [h₀.rms_sq ((Quiet.solid q).product hu),mul_pow,h₀.rms_sq hu]
  simp only [norm_mul,mul_pow,h₀.scale _ hu.length.square]

theorem Mean.rms_control (hu : Quiet U) (hv : Quiet V) (hc : 0 ≤ c)
    (he : ∀ x, ‖U x‖ ≤ c*‖V x‖) : rms φ U ≤ c*rms φ V := by
  have h₁ := h₀.rms_mono hu ((Quiet.solid (c:ℂ)).product hv) (fun x => by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact he x)
  rwa [h₀.rms_mul hv,Complex.norm_real,Real.norm_of_nonneg hc] at h₁

theorem Mean.rms_add (hu : Quiet U) (hv : Quiet V) :
    rms φ (fun x => U x + V x) ≤ rms φ U+rms φ V := by
  refine le_of_sq_le_sq ?_ (add_nonneg (rms_nn ..) (rms_nn ..))
  have h₁ := (Quiet.fixed 2).prod (hu.length.prod hv.length)
  have h₂ := (hu.length.square.plus h₁).plus hv.length.square
  rw [h₀.rms_sq (hu.plus hv)]
  apply (h₀.mono (hu.plus hv).length.square h₂ (fun x => by
    simpa only [add_sq,mul_assoc] using pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (U x) (V x)) 2)).trans
  have he : φ (fun x => ‖U x‖*‖V x‖) ≤ rms φ U*rms φ V := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nn ..) (rms_nn ..))
    rw [mul_pow,h₀.rms_sq hu,h₀.rms_sq hv]
    exact h₀.schwarz hu.length hv.length
  rw [h₀.plus (hu.length.square.plus h₁) hv.length.square,h₀.plus hu.length.square h₁,
    h₀.scale _ (hu.length.prod hv.length),← h₀.rms_sq hu,← h₀.rms_sq hv]
  linarith only [he]

end Exciton.Glaze
