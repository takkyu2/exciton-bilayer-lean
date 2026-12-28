module

public import Exciton.MicaWatch

/-! Differentiating a bounded observable under the real Gaussian posterior. -/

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

structure Traced (r : E → ℝ) (b : E → E) : Prop where
  val : Quiet r
  grad : Quiet b
  slope : ∀ x y s, HasDerivAt (fun t : ℝ => r (x+t • y)) (dot y (b (x+s • y))) s

def ripple (g : E → E) (r : E → ℝ) (b : E → E) (x : E) := b x - r x • g x

def relay (f : E → ℝ) (g : E → E) (a : E) (r : E → ℝ) (b : E → E) (x : E) :=
  watch f a (ripple g r b) x + watch f a r x • force f g a x

theorem Traced.ripple (h : Traced r b) (hg : Quiet g) : Quiet (Glaze.ripple g r b) :=
  h.grad.minus (h.val.times hg)

theorem Mild.ripple_deriv (j : Mild f g H D a) (hr : Traced r b) (x y : E) (s t : ℝ) :
    HasDerivAt (fun k : ℝ => grain f a (x+k • y) t * r (x+k • y+t • a))
      (grain f a (x+s • y) t * dot y (ripple g r b (x+s • y+t • a))) s := by
  have hh : HasDerivAt (fun k : ℝ => r (x+k • y+t • a)) (dot y (b (x+s • y+t • a))) s := by
    simp only [Jet.transpose x a y t]
    exact hr.slope _ _ _
  convert (j.grain_deriv a x y s t).fun_mul hh using 1
  simp only [loss,flow,ripple,map_sub,map_smul,smul_eq_mul]
  ring

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem Mild.ripple_integral (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b)
    (x y : E) (s : ℝ) :
    HasDerivAt (fun k : ℝ => ∫ t, grain f a (x+k • y) t * r (x+k • y+t • a))
      (∫ t, grain f a (x+s • y) t * dot y (ripple g r b (x+s • y+t • a))) s := by
  obtain ⟨K,N,hK,_,h⟩ := j.local_bounds x y s
  have hv := (hr.ripple hg).test y
  obtain ⟨R,hR,h₁⟩ := hv.limit
  have hi : ∀ w, Integrable (fun t => grain f a w t * r (w+t • a)) :=
    fun w => (j.tail w).integrable (hr.val.slow w a)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun k t : ℝ => grain f a (x+k • y) t * r (x+k • y+t • a))
    (F':=fun k t : ℝ => grain f a (x+k • y) t * dot y (ripple g r b (x+k • y+t • a)))
    (Metric.ball_mem_nhds s zero_lt_one)
    (Eventually.of_forall fun _ => (hi _).aestronglyMeasurable) (hi _)
    ((j.grain_cont ..).mul (hv.cont ..)).aestronglyMeasurable
    (Eventually.of_forall fun t k hk => ?_) (hood_finite.const_mul (K*R))
    (Eventually.of_forall fun t k _ => j.ripple_deriv hr x y k t)).2
  exact hood_bound hK t (h k hk t).1 ((h₁ _).trans
    (le_mul_of_one_le_right hR ((glass_one t).trans (glass_sq t))))

theorem Mild.watch_dot (j : Mild f g H D a) (hb : Quiet b) (x : E) (T : E →ₗ[ℝ] ℝ) :
    T (watch f a b x) = Expect (post f a x) (fun t => T (b (x+t • a))) := by
  rw [watch_eq]
  exact normalize_test (p:=grain f a x) (U:=fun t => b (x+t • a)) T
    ((j.tail x).integrable (hb.slow ..))

theorem Mild.force_quiet (j : Mild f g H D a) (hg : Quiet g) : Quiet (force f g a) := by
  have he : force f g a = watch f a g := funext fun x => (watch_eq f a g x).symm
  rw [he]
  exact j.quiet hg

theorem Mild.traced (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b) :
    Traced (watch f a r) (relay f g a r b) := by
  have h₁ := j.quiet hr.val
  have h₂ := j.quiet (hr.ripple hg)
  have h₃ := h₁.times (j.force_quiet hg)
  obtain ⟨K,hK,h₄⟩ := h₂.limit
  obtain ⟨R,hR,h₅⟩ := h₃.limit
  refine ⟨h₁,⟨fun x y => (h₂.cont x y).add (h₃.cont x y),K+R,by positivity,
    fun x => (norm_add_le ..).trans (add_le_add (h₄ x) (h₅ x))⟩,fun x y s => ?_⟩
  have h := ((j.mass_derivative x y s).fun_inv (j.mass_pos _).ne').fun_mul
    (j.ripple_integral hg hr x y s)
  rw [relay,map_add,map_smul,smul_eq_mul,j.watch_dot (hr.ripple hg),force,map_smul,smul_eq_mul]
  simp only [watch_eq,smul_eq_mul,Expect,post,mul_assoc,integral_const_mul]
  convert h using 1
  ring

end Exciton.Glaze
