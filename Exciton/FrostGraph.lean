module

public import Exciton.FrostPrimitive

/-! A Gaussian smoothing of the log density propagates every admissible graph bound. -/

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

def ray (a : E) := (dot a).smulRight a

omit [FiniteDimensional ℝ E] in
theorem ray_apply (a y : E) : ray a y = dot a y • a := rfl

omit [FiniteDimensional ℝ E] in
theorem ray_zero : ray (0:E) = 0 := by ext; rw [ray_apply,smul_zero,LinearMap.zero_apply]

theorem Mild.idle (j : Mild f g H D (0:E)) (x : E) :
    response j x = H x := by
  ext y
  have hh (T : E →ₗ[ℝ] ℝ) : T (response j x y) = T (H x y) := by
    rw [j.hess_avg]
    simp only [smul_zero,add_zero,scatter,(j.posterior x).expect_const,sub_self,sub_zero]
  let b := response j x y - H x y
  have hb : ‖b‖^2 = 0 := by
    rw [← dot_self]
    change dot b (response j x y-H x y) = 0
    rw [map_sub,hh,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hb))

theorem Mild.line (j : Mild f g H D a) (ha : a ≠ 0) (x : E) :
    ∃ P : ℝ → E →ₗ[ℝ] E, Line (post f a x) P (fun t => H (x+t • a)) (dot a) a ∧
      Smooths (post f a x) P (fun t => H (x+t • a)) (dot a) a (response j x) := by
  obtain ⟨P,hd,he,hf⟩ := j.primitive x a ha
  have slow (y : E) := primitive_slow j.toJet hd y
  have hs : Slow (score P (dot a) a) := Slow.param.plus ((slow a).test _)
  refine ⟨P,⟨⟨j.posterior x,?_,(j.post_tail x).joint hs Slow.param⟩,hd,?_,fun y T =>
    (j.post_tail x).joint hs ((slow y).test T),fun y T =>
    (j.post_tail x).joint ((slow y).test _) ((slow a).test T),fun y T =>
    (j.post_tail x).integrable ((j.slow_h x a y).test T)⟩,?_⟩
  · intro t
    rw [score,he]
    unfold post
    convert (j.hold x a t).const_mul (mass f a x)⁻¹ using 1
    ring
  · intro t
    have hi := (dot_abs a (H (x+t • a) a)).trans
      (mul_le_mul_of_nonneg_left (j.bound _ _) (norm_nonneg a))
    linarith only [(abs_le.mp hi).1,j.small]
  intro y T
  simp only [he,hf]
  exact j.hess_avg x y T

theorem Mild.graph (j : Mild f g H D a)
    (hb : Fits W (B+ray a) d) (hb' : Fits W B d)
    (hg : ∀ x, Graph W (B+ray a) (H x) z d c) (x : E) :
    Graph W B (response j x) z d c := by
  by_cases ha : a = 0
  · subst a
    rw [j.idle]
    simpa only [ray_zero,add_zero] using hg x
  obtain ⟨P,hl,hs⟩ := j.line ha x
  exact hl.graph hs hb hb' fun _ => hg _

end Exciton.Glaze
