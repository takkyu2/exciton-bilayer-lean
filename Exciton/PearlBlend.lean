module

public import Exciton.PearlDye

/-! Separation of a global real column and local complex columns with a uniform error. -/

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

theorem Moving.mix_dye (h₀ : Moving Ω Ω' H H' d ε S₀ A₁ δ) (hw : Reciprocal Ω' W M)
    (hz : z ∈ S₀) (ha : w ∈ S₀) (hk : 0 < K) (hc : 0 < c)
    (h₁ : ‖W z‖ ≤ K) (h₂ : ‖M w‖ ≤ c) (hh : Recorded Ω H d z 2 h)
    (ht : Paint Ω H d w T) (hv : Quiet V) (he : ∀ x, ‖V x - T x*(h x:ℂ)‖ ≤ ζ)
    (x : E) :
    ‖Glaze.dye A₁ V x - Glaze.dye A₁ T x*(A₁ h x:ℂ)‖ ≤ 2*(ζ+δ*(K*c)) := by
  have hr := h₀.mixed W M hw z hz w ha K c hk hc h₁ h₂ h _ _ _ hh ht.1 x
  have hi := h₀.mixed W M hw z hz w ha K c hk hc h₁ h₂ h _ _ _ hh ht.2 x
  have h₃ := (h₀.mean x).mixed hh.quiet ht.1.quiet hv.real (u:=ζ) (fun y => by
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,mul_comm (h y)] using (Complex.abs_re_le_norm _).trans (he y)) hr
  have h₄ := (h₀.mean x).mixed hh.quiet ht.2.quiet hv.imag (u:=ζ) (fun y => by
    simpa only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,mul_comm (h y)] using (Complex.abs_im_le_norm _).trans (he y)) hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [two_mul]
  simpa only [Glaze.dye,tint,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,sub_zero,mul_comm (A₁ h x)]
    using add_le_add h₃ h₄

variable [FiniteDimensional ℝ E]

theorem Moving.corrects (h₀ : Moving Ω Ω' H H' d ε S₀ A₁ δ) (hf : Base Ω' f g H' ε)
    (hd : ε ≤ 1/12000) (hp : ClearPath Ω' W l) (hw : Reciprocal Ω' W M)
    (hw' : Reciprocal Ω' W' M') (hz : z ∈ S₀) (ha : w ∈ S₀) (hk : 0 < K) (hc : 0 < c)
    (h₁ : ‖W' z‖ ≤ K) (h₂ : ‖M' w‖ ≤ c) (h₃ : ‖W z‖ ≤ 1000) (h₄ : ‖M w‖ ≤ α/1000)
    (hh : Recorded Ω H d z 2 h) (ht : Paint Ω H d w T)
    (hm : ∀ x, ‖T x-1‖ ≤ electricSlack)
    (hv : Quiet V) (he : ∀ x, ‖V x - T x*(h x:ℂ)‖ ≤ ζ)
    (hs : upkeep^n₀ * (2*(ζ+δ*(K*c))) ≤ 1/1000) :
    Corrects W f (A₁ h) (Glaze.dye A₁ V) l α n₀ := by
  have hr := h₀.record z hz _ _ hh
  refine ⟨h₀.dye hv,hr.1,_,_,_,h₀.factor ha ht hm hw hf.jet.nn hd h₄,
    (hf.ready_path hd hp).2 _ _ _ hr,?_,hs,
    h₀.mix_dye hw' hz ha hk hc h₁ h₂ hh ht hv he⟩
  exact (mul_le_mul hd h₃ (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Exciton.Glaze
