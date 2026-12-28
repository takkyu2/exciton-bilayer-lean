module

public import Exciton.OpalPass

/-! A real multiplicative weight with small logarithmic derivative. -/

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

structure Gentle (W : E →ₗ[ℝ] E) (h : E → ℝ) (α η : ℝ) : Prop where
  traced : ∃ b, Traced h b ∧ ∀ y x, |dot y (b x)| ≤ η*α*‖W y‖*h x
  nn : 0 ≤ η
  small : η ≤ 1/1000
  pos : ∀ x, 0 ≤ h x

omit [FiniteDimensional ℝ E] in
theorem Gentle.quiet (hh : Gentle W h α η) : Quiet h :=
  (Classical.choose_spec hh.traced).1.val

variable (e : Lantern W P l α τ f g H D)
include e

theorem Gentle.variation (hh : Gentle W h α η) (x : E) :
    let φ := survey l f x
    rms φ (centre φ (fun z => (h z:ℂ))) ≤ 2*(8*η)*rms φ (fun z => (h z:ℂ)) := by
  intro φ
  have hn := hh.nn
  obtain ⟨_,ht,hb⟩ := hh.traced
  apply e.sigma ht.complex ht.val.complex (by positivity)
  intro y hy z
  rw [ht.pulse_complex,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_of_nonneg (hh.pos _)]
  linarith only [hb y z,mul_le_mul_of_nonneg_right (e.upper y hy) (mul_nonneg hn (hh.pos z))]

theorem Gentle.rms_bound (hh : Gentle W h α η) (x : E) :
    rms (survey l f x) (fun z => (h z:ℂ)) ≤ 101/100*examine l f h x := by
  have hv := ((e.mean x).spread hh.quiet.complex (by linarith only [hh.small])
    (hh.variation e x)).2
  have hn := (e.mean x).nn hh.quiet hh.pos
  rw [(e.mean x).tint_real,Complex.norm_real,Real.norm_of_nonneg hn] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ hh.nn hh.small 2]) hn)

theorem Gentle.centre_bound (hh : Gentle W h α η) (x : E) :
    rms (survey l f x) (centre (survey l f x) (fun z => (h z:ℂ))) ≤
      17*η*examine l f h x := by
  have he := hh.variation e x
  have hn : 0 ≤ examine l f h x := (e.mean x).nn hh.quiet hh.pos
  linarith only [he,mul_le_mul_of_nonneg_left (hh.rms_bound e x) hh.nn,mul_nonneg hh.nn hn]

end Exciton.Glaze
