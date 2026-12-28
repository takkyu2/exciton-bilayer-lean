module

public import Exciton.PearlTone

/-! Continuity in a bounded observation parameter throughout a real Gaussian sweep. -/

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

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable {L₀ : E →ₗ[ℝ] ℝ} {S₀ : Submodule ℝ E}
open Boreas.Vortex

variable [FiniteDimensional ℝ E] {R : ℝ → E → ℝ}

theorem Ready.parameter (h : Ready l K H) (j : Jet f g H (2*K))
    (hr : ∀ s, Quiet (R s)) (hb : ∀ s x, ‖R s x‖ ≤ 1) (hc : ∀ x, Continuous (fun s => R s x))
    (x : E) : Continuous (fun s => examine l f (R s) x) := by
  induction l generalizing R f g H with
  | nil => exact hc x
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    apply ih h₁ h₂ (R:=fun s => watch f a (R s)) (fun s => hm.quiet (hr s))
      (fun s => hm.watch_bound (hr s) (hb s))
    intro y
    have hp := hm.posterior y
    refine continuous_iff_continuousAt.mpr fun s => continuousAt_of_dominated
      (F:=fun r t => post f a y t • R r (y+t • a))
      (Eventually.of_forall fun r => (hm.watches (hr r) y).aestronglyMeasurable)
      (Eventually.of_forall fun r => Eventually.of_forall fun t => ?_) hp.finite
      (Eventually.of_forall fun t => ((hc (y+t • a)).continuousAt.const_smul (post f a y t)))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp.nn t)]
    exact mul_le_of_le_one_right (hp.nn _) (hb ..)

theorem Tray.real_cont (e : Tray l f g H D) (L₀ : E →ₗ[ℝ] ℝ) (x : E) :
    Continuous (fun s : ℝ => (glint l f (phasor (s • L₀)) x).re) := by
  refine (e.frame.ready e.jet e.small).parameter (e.jet.enlarge (by linarith only [e.jet.nn]))
    (R:=fun s x => (phasor (s • L₀) x).re)
    (fun s => (phasor_pure _).tone.quiet.real) (fun _ _ =>
    (Complex.abs_re_le_norm _).trans (phasor_norm ..).le) (fun z => ?_) x
  simp only [phasor_re,LinearMap.smul_apply,smul_eq_mul]
  exact Real.continuous_cos.comp (continuous_id.mul (continuous_const (y:=L₀ z)))

end Exciton.Glaze
