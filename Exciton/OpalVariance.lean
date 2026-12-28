module

public import Exciton.OpalMoment

/-! Variance as a centered second moment and the orthogonal decomposition of the norm. -/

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

def centre (φ : (E → ℝ) → ℝ) (U : E → ℂ) (x : E) := U x - tint φ U

theorem Quiet.centre (hu : Quiet U) (φ : (E → ℝ) → ℝ) : Quiet (Glaze.centre φ U) :=
  hu.minus (Quiet.solid _)

variable (h₀ : Mean φ)
include h₀

theorem Mean.components (hu : Quiet U) : rms φ U ^2 =
    φ (fun x => (U x).re*(U x).re) + φ (fun x => (U x).im*(U x).im) := by
  rw [h₀.rms_sq hu]
  simp only [Complex.sq_norm,Complex.normSq_apply,h₀.plus (hu.real.prod hu.real)
    (hu.imag.prod hu.imag)]

theorem Mean.variance (hu : Quiet U) : rms φ (centre φ U)^2 = rms φ U^2 - ‖tint φ U‖^2 := by
  rw [h₀.rms_sq (hu.centre φ)]
  let q := tint φ U
  have he : (fun x => ‖centre φ U x‖^2) =
      fun x => ‖U x‖^2+‖q‖^2-2*(conj q * U x).re := by
    funext x
    simp only [centre,q,Complex.sq_norm,Complex.normSq_sub,mul_comm (conj _)]
  have hh := ((Quiet.solid (conj q)).product hu).real
  rw [he,h₀.minus (hu.length.square.plus (Quiet.fixed _)) ((Quiet.fixed 2).prod hh),
    h₀.plus hu.length.square (Quiet.fixed _),h₀.fixed,h₀.scale _ hh,← h₀.rms_sq hu]
  have ha := h₀.tint_mul (conj q) hu
  change tint φ _ = conj q * q at ha
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at ha
  have ht := congrArg Complex.re ha
  simp only [tint,Complex.ofReal_re] at ht
  change _ = rms φ U^2 - ‖q‖^2
  rw [ht]
  ring

theorem Mean.rms_const (q : ℂ) : rms φ (fun _ => q) = ‖q‖ := by
  simp only [rms,h₀.fixed,Real.sqrt_sq (norm_nonneg _)]

end Exciton.Glaze
