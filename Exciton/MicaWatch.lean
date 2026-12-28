module

public import Exciton.MicaTilt

/-! Bounded line-continuous functions and real posterior averages. -/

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : E → V}

structure Quiet (J : E → V) : Prop where
  cont : ∀ x y, Continuous (fun s : ℝ => J (x+s • y))
  limit : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖J x‖ ≤ K

omit [NormedSpace ℝ V] in
theorem Quiet.slow (h : Quiet J) (x a : E) : Slow (fun t : ℝ => J (x+t • a)) := by
  obtain ⟨K,hk,h₁⟩ := h.limit
  exact Slow.weak (h.cont _ _) (fun _ => h₁ _) hk

omit [NormedSpace ℝ V] in
theorem Quiet.minus {G : E → V} (h : Quiet J) (h' : Quiet G) :
    Quiet (fun x => J x-G x) := by
  obtain ⟨K,hk,h₁⟩ := h.limit
  obtain ⟨R,hr,h₂⟩ := h'.limit
  exact ⟨fun x y => (h.cont x y).sub (h'.cont x y),K+R,by positivity,
    fun x => (norm_sub_le ..).trans (add_le_add (h₁ x) (h₂ x))⟩

theorem Quiet.times (hr : Quiet r) (h : Quiet J) : Quiet (fun x => r x • J x) := by
  obtain ⟨K,hk,h₁⟩ := hr.limit
  obtain ⟨R,hh,h₂⟩ := h.limit
  refine ⟨fun x y => (hr.cont x y).smul (h.cont x y),K*R,by positivity,fun x => ?_⟩
  rw [norm_smul]
  exact mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) hk

theorem Quiet.prod (hr : Quiet r) (hh : Quiet h) : Quiet (fun x => r x*h x) := hr.times hh

theorem Quiet.test (h : Quiet g) (a : E) : Quiet (fun x => dot a (g x)) := by
  obtain ⟨K,hk,h₁⟩ := h.limit
  refine ⟨fun x y => (continuous_const.inner (𝕜:=ℝ) (h.cont x y)),‖a‖*K,by positivity,fun x => ?_⟩
  rw [Real.norm_eq_abs]
  exact (dot_abs ..).trans (mul_le_mul_of_nonneg_left (h₁ _) (norm_nonneg _))

def watch (f : E → ℝ) (a : E) (J : E → V) (x : E) :=
  ∫ t, post f a x t • J (x+t • a)

theorem watch_eq (f : E → ℝ) (a : E) (J : E → V) (x : E) :
    watch f a J x = (mass f a x)⁻¹ • (∫ t, grain f a x t • J (x+t • a)) := by
  simp only [watch,post,← smul_smul,integral_smul]

theorem Mild.watches (j : Mild f g H D a) (h : Quiet J) (x : E) :
    Integrable (fun t => post f a x t • J (x+t • a)) := (j.post_tail _).integrable (h.slow ..)

theorem Mild.watch_bound (j : Mild f g H D a) (h : Quiet J) (hk : ∀ y, ‖J y‖ ≤ K) (x : E) :
    ‖watch f a J x‖ ≤ K := by
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (j.watches h x).norm
    ((j.posterior x).constant K) (fun t => ?_)).trans ((j.posterior x).expect_const _).le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ((j.posterior x).nn _)]
  exact mul_le_mul_of_nonneg_left (hk _) ((j.posterior _).nn _)

variable [FiniteDimensional ℝ E]

theorem Mild.quiet (j : Mild f g H D a) (h : Quiet J) : Quiet (watch f a J) := by
  obtain ⟨K,hk,h₁⟩ := h.limit
  refine ⟨fun x y => ?_,K,hk,j.watch_bound h h₁⟩
  simp only [watch_eq]
  refine ((j.mass_cont x y).inv₀ (fun _ => (j.mass_pos _).ne')).smul ?_
  refine continuous_iff_continuousAt.mpr fun r => ?_
  obtain ⟨R,N,hR,_,hv⟩ := j.local_bounds x y r
  refine continuousAt_of_dominated
    (F:=fun s t : ℝ => grain f a (x+s • y) t • J (x+s • y+t • a))
    (Eventually.of_forall fun _ => ((j.grain_cont ..).smul (h.cont ..)).aestronglyMeasurable)
    ((eventually_mem_set.mpr (Metric.ball_mem_nhds r zero_lt_one)).mono fun s hs =>
      Eventually.of_forall fun t => hood_bound hR t (hv s hs t).1
        ((h₁ _).trans (le_mul_of_one_le_right hk ((glass_one t).trans (glass_sq t)))))
    (hood_finite.const_mul (R*K)) (Eventually.of_forall fun t => ?_)
  simp only [Jet.transpose x a y t]
  exact (j.grain_deriv a x y r t).continuousAt.smul (h.cont _ _).continuousAt

end Exciton.Glaze
