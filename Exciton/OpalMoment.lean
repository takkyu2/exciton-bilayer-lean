module

public import Exciton.OpalNorm

/-! Second moments and the Cauchy bound for a product of complex observations. -/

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

def rms (φ : (E → ℝ) → ℝ) (U : E → ℂ) := Real.sqrt (φ (fun x => ‖U x‖^2))

theorem rms_nn {E : Type} (φ : (E → ℝ) → ℝ) (U : E → ℂ) : 0 ≤ rms φ U := Real.sqrt_nonneg _

variable (h₀ : Mean φ)
include h₀

theorem Mean.rms_sq (hu : Quiet U) : rms φ U ^2 = φ (fun x => ‖U x‖^2) :=
  Real.sq_sqrt (h₀.nn hu.length.square (fun _ => sq_nonneg _))

theorem Mean.schwarz (hr : Quiet r) (hh : Quiet h) :
    φ (fun x => r x*h x)^2 ≤ φ (fun x => r x^2)*φ (fun x => h x^2) := by
  have he : discrim (φ (fun x => r x^2)) (2*φ (fun x => r x*h x)) (φ (fun x => h x^2)) ≤ 0 := by
    apply discrim_le_zero
    intro t
    have h₁ := (Quiet.fixed (t*t)).prod hr.square
    have h₂ := (Quiet.fixed (2*t)).prod (hr.prod hh)
    have hw := h₀.nn ((h₁.plus h₂).plus hh.square)
      (fun x => by linarith only [sq_nonneg (t*r x+h x)])
    rw [h₀.plus (h₁.plus h₂) hh.square,h₀.plus h₁ h₂,h₀.scale _ hr.square,
      h₀.scale _ (hr.prod hh)] at hw
    linarith only [hw]
  unfold discrim at he
  linarith only [he]

theorem Mean.cauchy (hu : Quiet U) (hv : Quiet V) :
    ‖tint φ (fun x => U x*V x)‖ ≤ rms φ U*rms φ V := by
  apply (h₀.tint_norm (hu.product hv)).trans
  simp only [norm_mul]
  refine le_of_sq_le_sq ?_ (mul_nonneg (rms_nn ..) (rms_nn ..))
  rw [mul_pow,h₀.rms_sq hu,h₀.rms_sq hv]
  exact h₀.schwarz hu.length hv.length

theorem Mean.rms_norm (hu : Quiet U) : φ (fun x => ‖U x‖) ≤ rms φ U := by
  refine le_of_sq_le_sq ?_ (rms_nn ..)
  rw [h₀.rms_sq hu]
  simpa only [mul_one,one_pow,h₀.fixed] using h₀.schwarz hu.length (Quiet.fixed 1)

theorem Mean.rms_le (hu : Quiet U) : ‖tint φ U‖ ≤ rms φ U :=
  (h₀.tint_norm hu).trans (h₀.rms_norm hu)

end Exciton.Glaze
