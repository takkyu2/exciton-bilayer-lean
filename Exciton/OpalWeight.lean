module

public import Exciton.OpalGentle

/-! Transport a nonnegative density multiplier, with the same reduction of its derivative. -/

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
theorem gentle_one (W : E →ₗ[ℝ] E) (ha : 0 ≤ α) (hn : 0 ≤ η) (ht : η ≤ 1/1000) :
    Gentle W (fun _ => 1) α η := by
  refine ⟨⟨fun _ => 0,⟨Quiet.fixed _,⟨fun _ _ => continuous_const,0,le_rfl,by simp⟩,?_⟩,
    fun y x => ?_⟩,hn,ht,fun _ => zero_le_one⟩
  · intro x y s
    simpa using hasDerivAt_const s (1:ℝ)
  rw [map_zero,abs_zero]
  positivity

variable (e : Lantern W P l α τ f g H D)
include e

theorem Lantern.cast_eq (r : E → ℝ) :
    glint l f (fun x => (r x:ℂ)) = fun x => (examine l f r x:ℂ) :=
  funext fun x => (e.mean x).tint_real r

theorem Gentle.pass (hh : Gentle W h α η) (hs : 7*α ≤ 5*β) :
    Gentle W (examine l f h) β (4/5*η) := by
  have hn := hh.nn
  have ha := e.pos
  obtain ⟨b,ht,hb⟩ := hh.traced
  obtain ⟨b',ht'⟩ := e.column ht
  have hp : ∀ x, 0 ≤ examine l f h x := fun x => (e.mean x).nn ht.val hh.pos
  refine ⟨⟨b',ht',fun y x => ?_⟩,by positivity,by linarith only [hh.small],hp⟩
  have hw := e.rest_bound ht.complex (show 0 ≤ η*α*‖W y‖ by positivity) 0 y x (fun z => by
    rw [rest,zero_mul,sub_zero,ht.pulse_complex,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_real,Real.norm_of_nonneg (hh.pos _)]
    exact hb y z)
  have hv := mul_le_mul (hh.centre_bound e x) (e.shift y x) (rms_nn ..)
    (mul_nonneg (by positivity) (hp x))
  rw [rest,zero_mul,sub_zero,e.cast_eq,ht'.pulse_complex,Complex.norm_real,Real.norm_eq_abs] at hw
  linarith only [hw,hv,mul_le_mul_of_nonneg_right hs (mul_nonneg
    (mul_nonneg hn (norm_nonneg (W y))) (hp x)),
    mul_le_mul_of_nonneg_left (hh.rms_bound e x) (show 0 ≤ η*α*‖W y‖ by positivity),
    mul_nonneg (show 0 ≤ η*α*‖W y‖ by positivity) (hp x)]

end Exciton.Glaze
