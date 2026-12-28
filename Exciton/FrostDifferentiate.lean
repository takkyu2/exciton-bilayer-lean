module

public import Exciton.FrostForce

/-! Differentiation and continuity of the Hessian numerator by local Gaussian domination. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

theorem Mild.loss_dom (j : Mild f g H D a) (x y : E) (r : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ s ∈ Metric.ball r 1, ∀ t : ℝ,
      ‖loss f g a (x+s • y) y t‖ ≤ b t := by
  obtain ⟨K,N,hK,hN,h⟩ := j.local_bounds x y r
  refine ⟨_,hood_finite.const_mul (‖y‖*(K*N)),fun s hs t => ?_⟩
  obtain ⟨h₁,h₂⟩ := h s hs t
  rw [loss,norm_neg,Real.norm_eq_abs,mul_assoc ‖y‖ (K*N)]
  refine (dot_abs _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact hood_bound hK t h₁ (h₂.trans (mul_le_mul_of_nonneg_left (glass_sq t) hN))

theorem Mild.drag_dom (j : Mild f g H D a) (x y w : E) (r : ℝ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ s ∈ Metric.ball r 1, ∀ t : ℝ,
      ‖drag f g H a (x+s • y) w t‖ ≤ b t := by
  obtain ⟨K,N,hK,_,h⟩ := j.local_bounds x y r
  refine ⟨_,hood_finite.const_mul (K*((D+N^2)*‖w‖)),fun s hs t => ?_⟩
  exact hood_bound hK t (h s hs t).1 (liftH_bound j.toJet (h s hs t).2 w)

variable [FiniteDimensional ℝ E]

theorem Jet.drag_shift (j : Jet f g H D) (a x y w : E) (t : ℝ) :
    Continuous (fun r : ℝ => drag f g H a (x+r • y) w t) := by
  have hg : Continuous (fun r : ℝ => grain f a (x+r • y) t) :=
    continuous_iff_continuousAt.mpr fun r => (j.grain_deriv a x y r t).continuousAt
  unfold drag liftH
  simp only [transpose x a y t]
  exact hg.smul ((j.cont _ _ _).sub
    (((dot w).continuous_of_finiteDimensional.comp (j.grad_cont _ _)).smul (j.grad_cont _ _)))

theorem Mild.drag_continuous (j : Mild f g H D a) (x y w : E) :
    Continuous (fun s : ℝ => ∫ t, drag f g H a (x+s • y) w t) := by
  refine continuous_iff_continuousAt.mpr fun r => ?_
  obtain ⟨b,hb,h⟩ := j.drag_dom x y w r
  exact continuousAt_of_dominated (F:=fun s : ℝ => drag f g H a (x+s • y) w)
    (Eventually.of_forall fun _ => (j.drag_cont ..).aestronglyMeasurable)
    ((eventually_mem_set.mpr (Metric.ball_mem_nhds r zero_lt_one)).mono fun s hs =>
      Eventually.of_forall (h s hs)) hb
    (Eventually.of_forall fun t => (j.drag_shift a x y w t).continuousAt)

theorem Mild.mass_derivative (j : Mild f g H D a) (x y : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => mass f a (x+r • y)) (-dot y (push f g a (x+s • y))) s := by
  obtain ⟨b,hb,h⟩ := j.loss_dom x y s
  have ht := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r : ℝ => grain f a (x+r • y)) (F':=fun r : ℝ => loss f g a (x+r • y) y)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun _ => (j.grain_cont ..).aestronglyMeasurable) (j.tail _).finite
    (((dot y).continuous_of_finiteDimensional.comp (j.flow_cont a (x+s • y))).neg.aestronglyMeasurable)
    (Eventually.of_forall fun t r hr => h r hr t) hb
    (Eventually.of_forall fun t r _ => j.grain_deriv a x y r t)
  have hu : (∫ t, loss f g a (x+s • y) y t) = -dot y (push f g a (x+s • y)) := by
    unfold loss push
    rw [integral_neg]
    exact congrArg Neg.neg ((LinearMap.toContinuousLinearMap (dot y)).integral_comp_comm (j.flow_int _))
  exact hu ▸ ht.2

theorem Mild.push_derivative (j : Mild f g H D a) (x y : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => push f g a (x+r • y)) (∫ t, drag f g H a (x+s • y) y t) s := by
  obtain ⟨b,hb,h⟩ := j.drag_dom x y y s
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r : ℝ => flow f g a (x+r • y)) (F':=fun r : ℝ => drag f g H a (x+r • y) y)
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun _ => (j.flow_cont ..).aestronglyMeasurable) (j.flow_int _)
    (j.drag_cont ..).aestronglyMeasurable
    (Eventually.of_forall fun t r hr => h r hr t) hb
    (Eventually.of_forall fun t r _ => j.flow_deriv a x y r t)).2

end Exciton.Glaze
