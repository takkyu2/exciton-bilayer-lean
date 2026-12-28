module

public import Exciton.OpalPrice

/-! Prefix bounds for a spatially distributed real observation. -/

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

def Coated (W : E →ₗ[ℝ] E) (h : E → ℝ) (δ : ℝ) :=
  ∃ b, Traced h b ∧ ∀ x, ‖W (b x)‖ ≤ δ

def Follows (W : E →ₗ[ℝ] E) (f h : E → ℝ) (l : List E) (δ : ℝ) :=
  ∀ u v, l = u++v → Coated W (examine u f h) δ

theorem Coated.quiet (hh : Coated W h δ) : Quiet h := (Classical.choose_spec hh).1.val

theorem Follows.head (hh : Follows W f h l δ) : Coated W h δ := hh [] l rfl

theorem Follows.tail (hh : Follows W f h (l++m) δ) :
    Follows W (sweep l f) (examine l f h) m δ := by
  intro u v he
  rw [← examine_append]
  exact hh (l++u) v (by rw [he,List.append_assoc])

variable [FiniteDimensional ℝ E] (e : Lantern W P l α τ f g H D)
include e

theorem Coated.spread (hh : Coated W h δ) (x : E) :
    rms (survey l f x) (centre (survey l f x) (fun z => (h z:ℂ))) ≤ 16*δ*α := by
  obtain ⟨b,hb,ht⟩ := hh
  have hd := (norm_nonneg _).trans (ht x)
  have ha := e.pos
  have he := e.sigma hb.complex (Quiet.solid (1:ℂ)) (show 0 ≤ 8*δ*α by positivity)
    (fun y hy z => by
      rw [hb.pulse_complex,Complex.norm_real,Real.norm_eq_abs,norm_one,mul_one]
      linarith only [e.lower y hy (b z),
        mul_le_mul_of_nonneg_right (ht z) (show 0 ≤ α*‖y‖ by positivity)]) x
  rw [(e.mean x).rms_const,norm_one] at he
  linarith only [he]

theorem Coated.covar (hh : Coated W h δ) (hu : Beam W P U α τ) (x : E) :
    ‖glint l f (fun z => U z*(h z:ℂ)) x - glint l f U x*(examine l f h x:ℂ)‖ ≤
      300*τ*δ*α*‖glint l f U x‖ := by
  let φ := survey l f x
  have hm : Mean φ := e.mean x
  have hc := hm.cauchy (hu.tone.quiet.centre φ) (hh.quiet.complex.centre φ)
  rw [hm.covar hu.tone.quiet hh.quiet.complex,hm.tint_real] at hc
  have ht := e.tiny
  have ha := e.pos
  have hd : 0 ≤ δ := (norm_nonneg _).trans ((Classical.choose_spec hh).2 x)
  apply hc.trans
  apply (mul_le_mul (hu.variation e.toTray e.toCrest x) (hh.spread e x) (rms_nn ..)
    (mul_nonneg (by positivity) (rms_nn ..))).trans
  have hw := e.rms hu x
  linarith only [mul_le_mul_of_nonneg_right hw (show 0 ≤ τ*δ*α by positivity),
    show 0 ≤ τ*δ*α*‖glint l f U x‖ by positivity]

end Exciton.Glaze
