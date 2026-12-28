module

public import Exciton.OpalRatio

/-! Control the derivative of a centered residual after averaging. -/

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
theorem Relative.avg (h : Relative W P U V α τ η) (hm : Mean φ) (ha : 0 ≤ α)
    (ht : 0 ≤ τ) (q : ℂ) (y : E) :
    ‖tint φ (rest (residual U V q) (P y) y)‖ ≤
      (τ*rms φ (residual U V q)+η*rms φ V)*α*‖W y‖ := by
  have hq := (h.traced q).rest (P y) y
  have hr := (h.traced q).quiet
  have hv := h.tone.quiet
  have he := ((Quiet.fixed τ).prod hr.length).plus ((Quiet.fixed η).prod hv.length)
  have hh := hm.mono hq.length ((Quiet.fixed (α*‖W y‖)).prod he)
    (fun z => by linarith only [h.mixed q y z])
  rw [hm.scale _ he,hm.plus ((Quiet.fixed _).prod hr.length) ((Quiet.fixed _).prod hv.length),
    hm.scale _ hr.length,hm.scale _ hv.length] at hh
  apply (hm.tint_norm hq).trans
  apply hh.trans
  rw [mul_comm,mul_assoc _ α]
  have hn := h.nn
  gcongr
  · exact hm.rms_norm hr
  exact hm.rms_norm hv

variable (e : Lantern W P l α τ f g H D)
include e

theorem Relative.balance (h : Relative W P U V α τ η) (x : E)
    (hq : tint (survey l f x) (residual U V q) = 0) (y : E) :
    let φ := survey l f x
    ‖rest (glint l f (residual U V q)) (P y) y x‖ ≤
      (τ*rms φ (residual U V q)+η*rms φ V)*α*‖W y‖ +
        rms φ (residual U V q)*((1/750)*α*‖W y‖) := by
  intro φ
  have ht := (h.traced q).quiet
  have hm : Mean φ := e.mean x
  rw [e.rest (h.traced q)]
  have he := hm.cauchy (ht.centre φ) ((e.scent y).val.complex.centre φ)
  have hc : centre φ (residual U V q) = residual U V q :=
    funext fun z => by rw [centre,show tint φ _ = 0 from hq,sub_zero]
  apply (norm_sub_le ..).trans
  refine add_le_add (h.avg hm e.pos.le e.tiny _ _) (he.trans ?_)
  rw [hc]
  exact mul_le_mul_of_nonneg_left (e.shift y x) (rms_nn ..)

end Exciton.Glaze
