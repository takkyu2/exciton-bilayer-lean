module

public import Exciton.PearlCenter

/-! Two real columns give one complex local insertion after remote integration. -/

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

variable {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {H' : E → E →ₗ[ℝ] E} {A₁ : (E → ℝ) → E → ℝ}
    {W' M' : E →ₗ[ℝ] E} {ζ ξ : ℝ}

def dye (A₁ : (E → ℝ) → E → ℝ) (T : E → ℂ) (x : E) := tint (fun r => A₁ r x) T

def Paint (Ω : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop)
    (H : E → E →ₗ[ℝ] E) (d : ℝ) (z : E) (T : E → ℂ) :=
  Recorded Ω H d z 2 (fun x => (T x).re) ∧ Recorded Ω H d z 2 (fun x => (T x).im)

theorem Paint.quiet (h₀ : Paint Ω H d z T) : Quiet T := Quiet.pair h₀.1.quiet h₀.2.quiet

theorem Moving.dye (h₀ : Moving Ω Ω' H H' d ε S₀ A₁ δ) (ht : Quiet T) :
    Quiet (Glaze.dye A₁ T) :=
  Quiet.pair (h₀.bounded _ ht.real) (h₀.bounded _ ht.imag)

theorem Moving.factor (h₀ : Moving Ω Ω' H H' d ε S₀ A₁ δ) (hz : z ∈ S₀)
    (ht : Paint Ω H d z T) (hk : ∀ x, ‖T x-1‖ ≤ electricSlack)
    (hw : Reciprocal Ω' W M) (hn : 0 ≤ ε) (hd : ε ≤ 1/12000)
    (hu : ‖M z‖ ≤ α/1000) :
    SmallFactor W (Glaze.dye A₁ T) α electricRate electricSlack := by
  obtain ⟨b₁,h₁,hb₁⟩ := (h₀.record z hz _ _ ht.1).read hw.right hn
  obtain ⟨b₂,h₂,hb₂⟩ := (h₀.record z hz _ _ ht.2).read hw.right hn
  refine ⟨⟨⟨b₁,h₁⟩,⟨b₂,h₂⟩⟩,rate_pos.le,fun x => ?_,by norm_num [electricSlack],fun y x => ?_⟩
  · have hm := (h₀.mean x).close ht.quiet (Quiet.solid 1) hk
    rw [(h₀.mean x).tint_const] at hm
    exact hm
  have hs (b : E → E) (hb : ‖M (b x)‖ ≤ ε*‖M z‖) :
      ‖(dot y (b x):ℂ)‖ ≤ electricRate/4*α*‖W y‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,← hw.dual]
    have ha : 0 ≤ α := by linarith only [hu,norm_nonneg (M z)]
    apply (dot_abs ..).trans
    apply (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul hd hu (norm_nonneg _) (by norm_num)))
      (norm_nonneg _)).trans
    unfold electricRate
    linarith only [mul_nonneg ha (norm_nonneg (W y))]
  rw [pulse_eq (U:=Glaze.dye A₁ T) h₁ h₂]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_I,mul_one]
  linarith only [hs b₁ (hb₁ x),hs b₂ (hb₂ x)]

end Exciton.Glaze
