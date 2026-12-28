module

public import Exciton.OpalAverage

/-! Use the centered residual to measure the change of a complex ratio. -/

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

theorem Relative.estimate (t₀ : Relative W P U V α τ η) (hh : Gentle W h α η)
    (hk : 0 ≤ K) (hv : ∀ z, ‖residual U V q z‖ ≤ K*h z*‖U z‖)
    (x : E) (hu : glint l f U x ≠ 0) (hc : glint l f V x = q'*glint l f U x) :
    ‖q'-q‖ ≤ K*(1+18*η)*examine l f h x + 25*η*‖q'‖ := by
  let φ := survey l f x
  have hm : Mean φ := e.mean x
  have he : tint φ (residual U V q') = 0 := by
    rw [hm.residual t₀.base.tone.quiet t₀.tone.quiet]
    exact sub_eq_zero.mpr hc
  have hr := (t₀.traced q').quiet
  have hw := t₀.base.tone.quiet
  have hn := t₀.nn
  have hv' : rms φ (residual U V q') ≤ 25*η*‖q'‖*φ (fun z => ‖U z‖) := by
    have ha := e.residual_bound t₀ x he
    have hb := t₀.rms_est e x hu
    rw [hc,norm_mul] at hb
    have h₁ : ‖glint l f U x‖ ≤ φ (fun z => ‖U z‖) := hm.tint_norm hw
    change rms φ (residual U V q') ≤ 24*η*rms φ V at ha
    change rms φ V ≤ _ at hb
    linarith only [ha,mul_le_mul_of_nonneg_left hb hn,
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hn (norm_nonneg q')),
      mul_nonneg (mul_nonneg hn (norm_nonneg q')) (norm_nonneg (glint l f U x))]
  have ht := (Quiet.fixed K).prod (hh.quiet.prod hw.length)
  have hb := hm.mono ((Quiet.fixed ‖q'-q‖).prod hw.length) (ht.plus hr.length) (fun z => by
    rw [← norm_mul]
    have h₁ : (q'-q)*U z = residual U V q z - residual U V q' z := by unfold residual; ring
    rw [h₁]
    exact (norm_sub_le ..).trans (add_le_add_left (by simpa only [mul_assoc] using hv z) _))
  rw [hm.scale _ hw.length,hm.plus ht hr.length,hm.scale _ (hh.quiet.prod hw.length)] at hb
  have hg : ‖glint l f U x‖ ≤ φ (fun z => ‖U z‖) := hm.tint_norm hw
  apply le_of_mul_le_mul_right _ ((norm_pos_iff.mpr hu).trans_le hg)
  change _ ≤ (K*(1+18*η)*φ h+25*η*‖q'‖)*_
  have ht' : φ (fun z => h z*‖U z‖) ≤ _ := hh.weight e t₀.base x
  linarith only [hb,(hm.rms_norm hr).trans hv',mul_le_mul_of_nonneg_left ht' hk]

end Exciton.Glaze
