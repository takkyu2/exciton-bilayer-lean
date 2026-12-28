module

public import Exciton.PearlAdjust

/-! Real charged insertions at zero and at arbitrary admissible backgrounds. -/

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

variable [FiniteDimensional ℝ E]

theorem Process.off_center (t₀ : Process W P electricRate f l α 2 n₀)
    (e : Tray l f g H D) (hu : PureTone P U) (hv : Corrects W f h V l α n₀)
    (ha : 0 < α) (x : E) :
    |(glint l f (fun z => U z*V z) x).re| ≤ 3*‖glint l f U x‖ := by
  have hh : Quiet h := by obtain ⟨_,_,_,_,hh,_⟩ := hv.parts; exact hh.head.quiet
  have hx : ‖(examine l f h x:ℂ)‖ ≤ 2 := by
    change ‖(survey l f x h:ℂ)‖ ≤ 2
    rw [← (e.mean x).tint_real]
    exact (e.mean x).upper hh.complex (fun z => by simpa using hv.bounded z)
  have he := t₀.adjust e hu hv ha x
  apply (Complex.abs_re_le_norm _).trans
  have hh' := (norm_sub_norm_le _ _).trans he
  rw [norm_mul] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hx (norm_nonneg (glint l f U x)),
    norm_nonneg (glint l f U x)]

theorem Schedule.central (hs : Schedule W (volts L₀) electricRate l α 2 n₀)
    (he : Shining W f l) (e : Tray l f g H D) (hl : ∀ a ∈ l, a ∈ S₀)
    (hf : ∀ y ∈ S₀, shell f (-y) = shell f y) (ha : 0 < α)
    (hv : Corrects W f h V l α n₀) :
    let u := ‖glint l f (phasor L₀) 0‖
    1 ≤ upkeep^n₀ * u ∧ u*(examine l f h 0 - 1/32) ≤
      (glint l f (fun z => phasor L₀ z*V z) 0).re := by
  intro u
  have h₁ := hs.positive he e hl hf ha rate_pos.le
  have hn : 0 ≤ (glint l f (phasor L₀) 0).re := nonneg_of_mul_nonneg_right
    (zero_le_one.trans h₁) (pow_pos upkeep_pos _)
  have hu : u = (glint l f (phasor L₀) 0).re := by
    have hq := e.imag_zero hl hf L₀
    have hx := Complex.ext (z:=glint l f (phasor L₀) 0)
      (w:=((glint l f (phasor L₀) 0).re:ℂ)) rfl hq
    exact (congrArg norm hx).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn])
  refine ⟨by rwa [hu],?_⟩
  have h₂ := (abs_le.mp ((Complex.abs_re_le_norm _).trans
    ((hs.process he).adjust e (phasor_pure L₀) hv ha 0))).1
  rw [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,← hu] at h₂
  change - (u/32) ≤ _ at h₂
  linarith only [h₂]

end Exciton.Glaze
