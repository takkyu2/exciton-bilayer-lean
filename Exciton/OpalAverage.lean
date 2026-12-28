module

public import Exciton.OpalWeight

/-! A weighted first moment without a loss from an undisturbed constant multiplier. -/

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

omit [FiniteDimensional ℝ E] in
theorem Mean.around (h₀ : Mean φ) (hh : Quiet h) (hu : Quiet U) :
    φ (fun z => h z*‖U z‖) ≤ φ h*φ (fun z => ‖U z‖) +
      rms φ (centre φ (fun z => (h z:ℂ))) * rms φ U := by
  have he := h₀.schwarz (hh.minus (Quiet.fixed (φ h))) hu.length
  have hr := h₀.rms_sq (hh.complex.centre φ)
  simp only [centre,h₀.tint_real,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at hr
  rw [← hr,← h₀.rms_sq hu] at he
  have ha := le_of_sq_le_sq (he.trans_eq (mul_pow _ _ 2).symm)
    (mul_nonneg (rms_nn ..) (rms_nn ..))
  simp only [sub_mul] at ha
  rw [h₀.minus (hh.prod hu.length) ((Quiet.fixed _).prod hu.length),
    h₀.scale _ hu.length] at ha
  linarith only [ha]

variable (e : Lantern W P l α τ f g H D)
include e

theorem Gentle.weight (hh : Gentle W h α η) (hu : Beam W P U α τ) (x : E) :
    let φ := survey l f x
    φ (fun z => h z*‖U z‖) ≤ (1+18*η)*φ h*φ (fun z => ‖U z‖) := by
  intro φ
  have hm : Mean φ := e.mean x
  apply (hm.around hh.quiet hu.tone.quiet).trans
  have hp := hm.nn hh.quiet hh.pos
  have hn := hh.nn
  have hl := hm.nn hu.tone.quiet.length (fun _ => norm_nonneg _)
  have hc : rms φ U ≤ 101/100*φ (fun z => ‖U z‖) :=
    (e.rms hu x).trans (mul_le_mul (by norm_num) (hm.tint_norm hu.tone.quiet)
      (norm_nonneg _) (by norm_num))
  have h₁ : rms φ (centre φ (fun z => (h z:ℂ))) ≤ 17*η*φ h := hh.centre_bound e x
  linarith only [mul_le_mul h₁ hc (rms_nn ..) (by positivity),
    mul_nonneg (mul_nonneg hn hp) hl]

end Exciton.Glaze
