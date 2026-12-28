module

public import Exciton.FrostFormula

/-! One matrix primitive realizes both contractions of the gradient on the Gaussian line. -/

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

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem start_tensor (ha : a ≠ 0) (w : E) :
    ∃ R : E →ₗ[ℝ] E, R a = w ∧ ∀ y, dot a (R y) = dot y w := by
  let z := (‖a‖^2)⁻¹ • a
  have hz : dot a z = 1 := by
    dsimp only [z]
    rw [map_smul,smul_eq_mul,dot_self,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))]
  let R := (dot z).smulRight w + (dot w).smulRight z -
    (dot a w) • (dot z).smulRight z
  refine ⟨R,?_,fun y => ?_⟩
  · simp only [R,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
      LinearMap.smulRight_apply,dot_swap z a,dot_swap w a,hz,one_smul,add_sub_cancel_right]
  simp only [R,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,map_add,map_sub,map_smul,smul_eq_mul,hz,dot_swap w y]
  ring

theorem same_primitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v w : ℝ → V} (hu : ∀ t, HasDerivAt u (w t) t) (hv : ∀ t, HasDerivAt v (w t) t)
    (h : u 0 = v 0) (t : ℝ) : u t = v t := by
  have hd (r : ℝ) : HasDerivAt (u-v) 0 r := by
    simpa only [sub_self] using (hu r).sub (hv r)
  have hh := is_const_of_deriv_eq_zero (f:=u-v)
    (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simpa only [Pi.sub_apply,h,sub_self,sub_eq_zero] using hh

theorem Jet.primitive (j : Jet f g H D) (x a : E) (ha : a ≠ 0) :
    ∃ P : ℝ → E →ₗ[ℝ] E,
      (∀ t y, HasDerivAt (fun r => P r y) (H (x+t • a) y) t) ∧
      (∀ t, P t a = g (x+t • a)) ∧ (∀ t y, dot a (P t y) = dot y (g (x+t • a))) := by
  obtain ⟨R,h₀,h₁⟩ := start_tensor ha (g x)
  let P (t : ℝ) : E →ₗ[ℝ] E :=
    { toFun := fun y => R y + ∫ r in (0:ℝ)..t, H (x+r • a) y
      map_add' := by
        intro y z
        simp only [map_add,intervalIntegral.integral_add
          ((j.cont x a y).intervalIntegrable ..) ((j.cont x a z).intervalIntegrable ..)]
        abel
      map_smul' := by
        intro c y
        simp only [map_smul,RingHom.id_apply,intervalIntegral.integral_smul,smul_add] }
  have hd (t : ℝ) (y : E) : HasDerivAt (fun r => P r y) (H (x+t • a) y) t := by
    have hc := j.cont x a y
    exact (intervalIntegral.integral_hasDerivAt_right
      (hc.intervalIntegrable 0 t) hc.stronglyMeasurable.stronglyMeasurableAtFilter
      hc.continuousAt).const_add (R y)
  have hr (y : E) : P 0 y = R y := by simp [P]
  refine ⟨P,hd,fun t => ?_,fun t y => ?_⟩
  · exact same_primitive (fun r => hd r a) (j.slope x a) (by rw [hr,h₀,zero_smul,add_zero]) t
  refine same_primitive (v:=fun r : ℝ => dot y (g (x+r • a))) (fun r => linear_deriv (hd r y) (dot a)) (fun r => ?_) ?_ t
  · rw [j.symm]
    exact linear_deriv (j.slope x a r) (dot y)
  rw [hr,h₁,zero_smul,add_zero]

omit [FiniteDimensional ℝ E] in
theorem primitive_slow {P : ℝ → E →ₗ[ℝ] E}
    (j : Jet f g H D) (hd : ∀ t y, HasDerivAt (fun r => P r y) (H (x+t • a) y) t) (y : E) :
    Slow (fun t => P t y) := by
  have h := j.nn
  refine ⟨continuous_iff_continuousAt.mpr fun t => (hd t y).continuousAt,
    ‖P 0 y‖ + D*‖y‖,by positivity,fun t => ?_⟩
  have hh := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=fun r => P r y) (C:=D*‖y‖) (fun s _ => (hd s y).differentiableAt)
    (fun s _ => by rw [(hd s y).deriv]; exact j.bound _ _)
    (Set.mem_univ 0) (Set.mem_univ t)
  rw [sub_zero,Real.norm_eq_abs] at hh
  have hu := mul_le_mul_of_nonneg_left (glass_abs t) (mul_nonneg j.nn (norm_nonneg y))
  linarith only [hu,hh,le_mul_of_one_le_right (norm_nonneg (P 0 y)) (glass_one t),
    norm_sub_norm_le (P t y) (P 0 y)]

end Exciton.Glaze
