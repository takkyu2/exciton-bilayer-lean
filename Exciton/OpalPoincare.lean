module

public import Exciton.OpalTray

/-! Poincare bounds for the oscillation of a complex signal in a gradient block. -/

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

variable [FiniteDimensional ℝ E]

variable (e : Tray l f g H D)
include e

theorem Tray.real_var (hr : Traced r b) (hh : Quiet h)
    (he : ∀ y, cov l y = y → ∀ x, (dot y (b x))^2 ≤ h x * ‖y‖^2)
    (hn : ∀ x, 0 ≤ h x) (x : E) :
    survey l f x (fun z => r z*r z) - survey l f x r*survey l f x r ≤ 2*survey l f x h := by
  have hp := e.frame.poincare e.jet e.small e.grad hr hh he hn x
  change survey l f x _ + survey l f x r * survey l f x r ≥ 0 at hp
  rw [(e.mean x).minus ((Quiet.fixed _).prod hh) (hr.val.prod hr.val),
    (e.mean x).scale _ hh] at hp
  linarith only [hp]

theorem Tray.dev (hu : Toned U) (hh : Quiet h)
    (he : ∀ y, cov l y = y → ∀ x, ‖pulse U y x‖ ≤ h x * ‖y‖) (x : E) :
    rms (survey l f x) (centre (survey l f x) U)^2 ≤ 4*survey l f x (fun z => h z^2) := by
  have hq := hu.quiet
  obtain ⟨⟨b,hr⟩,b',hi⟩ := hu
  have hf (y : E) (hy : cov l y = y) (z : E) :
      (dot y (b z))^2+(dot y (b' z))^2 ≤ h z^2 * ‖y‖^2 := by
    have hm := pow_le_pow_left₀ (norm_nonneg _) (he y hy z) 2
    rw [Complex.sq_norm,Complex.normSq_apply,pulse_eq hr hi,mul_pow] at hm
    simpa [sq] using hm
  have h₁ := e.real_var hr hh.square (fun y hy z =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hf y hy z)) (fun _ => sq_nonneg _) x
  have h₂ := e.real_var hi hh.square (fun y hy z =>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hf y hy z)) (fun _ => sq_nonneg _) x
  rw [(e.mean x).variance hq,(e.mean x).components hq,Complex.sq_norm,Complex.normSq_apply]
  unfold tint
  dsimp only
  linarith only [h₁,h₂]

theorem Tray.sigma (hu : Toned U) (hv : Quiet V) (hc : 0 ≤ c)
    (he : ∀ y, cov l y = y → ∀ x, ‖pulse U y x‖ ≤ c*‖V x‖*‖y‖) (x : E) :
    rms (survey l f x) (centre (survey l f x) U) ≤ 2*c*rms (survey l f x) V := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (rms_nn ..))
  have he' := e.dev hu ((Quiet.fixed c).prod hv.length) he x
  simp only [mul_pow,(e.mean x).scale _ hv.length.square] at he'
  rw [mul_pow,(e.mean x).rms_sq hv]
  linarith only [he']

end Exciton.Glaze
