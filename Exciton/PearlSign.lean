module

public import Exciton.PearlCont
public import Exciton.PearlParity

/-! Following the real part from zero charge to full charge through nonvanishing expectations. -/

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

theorem Schedule.positive (hs : Schedule W (volts L₀) τ l α γ n₀)
    (he : Shining W f l) (e : Tray l f g H D) (hl : ∀ a ∈ l, a ∈ S₀)
    (hf : ∀ y ∈ S₀, shell f (-y) = shell f y) (ha : 0 < α) (ht : 0 ≤ τ) :
    1 ≤ upkeep^n₀ * (glint l f (phasor L₀) 0).re := by
  let h := fun s : ℝ => (glint l f (phasor (s • L₀)) 0).re
  have hh (s : ℝ) (hv : s ∈ Set.Icc (0:ℝ) 1) : 1 ≤ upkeep^n₀ * |h s| := by
    have hp := hs.amend (P':=volts (s • L₀)) (fun y => by
      rw [volts_norm,volts_norm,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hv.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hv.2)
    have hu := phasor_pure (s • L₀)
    have hm := ((hp.process he).light (hu.beam W ha.le ht) zero_lt_one
      (fun z => (hu.unit z).ge) (fun z => (hu.unit z).le)).2 0
    have hx : (glint l f (phasor (s • L₀)) 0) = (h s:ℂ) :=
      Complex.ext rfl (e.imag_zero hl hf _)
    rw [hx,Complex.norm_real,Real.norm_eq_abs] at hm
    exact hm.1
  have hz : h 0 = 1 := by
    change survey l f 0 (fun z => (phasor ((0:ℝ) • L₀) z).re) = 1
    simp only [phasor_re,zero_smul,LinearMap.zero_apply,Real.cos_zero]
    exact (e.mean _).fixed _
  have h₁ : 0 ≤ h 1 := by
    by_contra! hn
    obtain ⟨s,hv,hz'⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
      (show Continuous h from e.real_cont L₀ 0).continuousOn
      (show (0:ℝ) ∈ Set.Icc (h 1) (h 0) from ⟨hn.le,zero_le_one.trans_eq hz.symm⟩)
    have := hh s hv
    rw [hz',abs_zero,mul_zero] at this
    exact zero_lt_one.not_ge this
  have := hh 1 ⟨zero_le_one,le_rfl⟩
  rw [abs_of_nonneg h₁] at this
  simpa only [h,one_smul] using this

end Exciton.Glaze
