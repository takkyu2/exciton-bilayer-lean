module

public import Exciton.MicaTrace

/-! The real response to adding a bounded observable and a displacement together. -/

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

variable [FiniteDimensional ℝ E]

theorem Mild.relay_formula (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b)
    (x : E) (T : E →ₗ[ℝ] ℝ) :
    T (relay f g a r b x) = Expect (post f a x) (fun t => T (b (x+t • a))) -
      scatter (post f a x) (fun t => r (x+t • a)) (fun t => T (g (x+t • a))) := by
  rw [relay,map_add,map_smul,smul_eq_mul,j.watch_dot (hr.ripple hg),j.force_avg]
  have hp := j.post_tail x
  have h := hp.joint (hr.val.slow x a) ((hg.slow x a).test T)
  have hb : FiniteMean (post f a x) (fun t => T (b (x+t • a))) :=
    hp.integrable ((hr.grad.slow x a).test T)
  simp only [ripple,map_sub,map_smul,smul_eq_mul]
  rw [expect_minus hb h.prod,scatter]
  change _ + Expect _ (fun t => r (x+t • a)) * _ = _
  ring

omit [FiniteDimensional ℝ E] in
theorem Quiet.plus {V : Type} [NormedAddCommGroup V] {J I : E → V} (h : Quiet J) (h' : Quiet I) :
    Quiet (fun x => J x+I x) := by
  obtain ⟨K,hk,h₁⟩ := h.limit
  obtain ⟨R,hr,h₂⟩ := h'.limit
  exact ⟨fun x y => (h.cont x y).add (h'.cont x y),K+R,by positivity,
    fun x => (norm_add_le ..).trans (add_le_add (h₁ x) (h₂ x))⟩

def joined (g : E → E) (r : E → ℝ) (y x : E) := dot y (g x)+r x
def coupled (H : E → E →ₗ[ℝ] E) (b : E → E) (y x : E) := H x y+b x

theorem Jet.joint (j : Jet f g H D) (hg : Quiet g) (hr : Traced r b) (y : E) :
    Traced (joined g r y) (coupled H b y) := by
  have hh : Quiet (fun x => H x y) :=
    ⟨fun x z => j.cont x z y,D*‖y‖,mul_nonneg j.nn (norm_nonneg _),fun _ => j.bound _ _⟩
  refine ⟨(hg.test y).plus hr.val,hh.plus hr.grad,fun x u s => ?_⟩
  rw [coupled,map_add,j.symm]
  exact (linear_deriv (j.slope x u s) (dot y)).fun_add (hr.slope x u s)

theorem Mild.joint_relay (j : Mild f g H D a) (hg : Quiet g) (hr : Traced r b) (y x : E) :
    relay f g a (joined g r y) (coupled H b y) x =
      response j x y + relay f g a r b x := by
  have ht := j.traced hg (j.joint hg hr y)
  have he (z : E) : watch f a (joined g r y) z =
      dot y (force f g a z) + watch f a r z := by
    rw [j.force_avg]
    have hp := j.post_tail z
    exact expect_plus (hp.integrable ((hg.slow z a).test (dot y))) (hp.integrable (hr.val.slow z a))
  let k := relay f g a (joined g r y) (coupled H b y) x -
    (response j x y + relay f g a r b x)
  have h := ht.slope x k 0
  simp only [he,zero_smul,add_zero] at h
  have h₁ := (linear_deriv (j.force_derivative x k 0) (dot y)).fun_add ((j.traced hg hr).slope x k 0)
  rw [zero_smul,add_zero,← response_apply j,j.symmetric] at h₁
  have hs : ‖k‖^2 = 0 := by
    rw [← dot_self]
    change dot k (_-_) = 0
    rw [map_sub,map_add,h.unique h₁,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hs))

end Exciton.Glaze
