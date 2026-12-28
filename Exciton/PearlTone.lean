module

public import Exciton.TwinRank
public import Exciton.VortSmooth

/-! Purely imaginary linear charges and their unit complex exponentials. -/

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

def volts (L₀ : E →ₗ[ℝ] ℝ) (x : E) := (L₀ x : ℂ)*Complex.I
def phasor (L₀ : E →ₗ[ℝ] ℝ) (x : E) := Complex.exp (volts L₀ x)

theorem phasor_norm (L₀ : E →ₗ[ℝ] ℝ) (x : E) : ‖phasor L₀ x‖ = 1 := by
  simp [phasor,volts,Complex.norm_exp]

theorem volts_norm (L₀ : E →ₗ[ℝ] ℝ) (x : E) : ‖volts L₀ x‖ = |L₀ x| := by
  simp [volts]

theorem phasor_re (L₀ : E →ₗ[ℝ] ℝ) (x : E) : (phasor L₀ x).re = Real.cos (L₀ x) := by
  simp [phasor,volts,Complex.exp_re]

theorem phasor_im (L₀ : E →ₗ[ℝ] ℝ) (x : E) : (phasor L₀ x).im = Real.sin (L₀ x) := by
  simp [phasor,volts,Complex.exp_im]

variable [FiniteDimensional ℝ E]

theorem phasor_pure (L₀ : E →ₗ[ℝ] ℝ) : PureTone (volts L₀) (phasor L₀) := by
  let v := raiseDual E L₀.toContinuousLinearMap
  have hd (x y : E) (s : ℝ) : HasDerivAt (fun t : ℝ => L₀ (x+t • y)) (L₀ y) s :=
    L₀.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (straight x y s)
  have hq : Quiet (phasor L₀) :=
    ⟨fun x y => continuous_iff_continuousAt.mpr fun s =>
      (((hd x y s).ofReal_comp.mul_const Complex.I).cexp).continuousAt,1,
      zero_le_one,fun x => (phasor_norm ..).le⟩
  have he (y : E) : dot y v = L₀ y := dot_raise _ _
  have hv : Quiet (fun _ : E => v) :=
    ⟨fun _ _ => continuous_const,‖v‖,norm_nonneg _,fun _ => le_rfl⟩
  have hv' : Quiet (fun _ : E => -v) :=
    ⟨fun _ _ => continuous_const,‖-v‖,norm_nonneg _,fun _ => le_rfl⟩
  refine ⟨⟨⟨_,hq.real,hq.imag.times hv',?_⟩,⟨_,hq.imag,hq.real.times hv,?_⟩⟩,phasor_norm _,
    fun y x => ?_⟩
  · intro x y s
    simp only [phasor_re,phasor_im,map_smul,map_neg,he,smul_eq_mul]
    simpa [neg_mul] using (hd x y s).cos
  · intro x y s
    simp only [phasor_im,phasor_re,map_smul,he,smul_eq_mul]
    exact (hd x y s).sin
  · simpa only [pulse,phasor,volts,zero_smul,add_zero,mul_comm] using
      ((hd x y 0).ofReal_comp.mul_const Complex.I).cexp.deriv

end Exciton.Glaze
