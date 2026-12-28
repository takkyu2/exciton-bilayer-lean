module

public import Exciton.FrostGrowth

/-! Line derivatives of a potential, a global Hessian bound and Taylor estimates. -/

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

def dot (a : E) : E →ₗ[ℝ] ℝ := innerₛₗ ℝ a

theorem dot_abs (a x : E) : |dot a x| ≤ ‖a‖ * ‖x‖ := abs_real_inner_le_norm ..

theorem dot_swap (a x : E) : dot a x = dot x a := real_inner_comm _ _

theorem dot_self (a : E) : dot a a = ‖a‖^2 := real_inner_self_eq_norm_sq _

structure Jet (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (D : ℝ) : Prop where
  value : ∀ x y t, HasDerivAt (fun s : ℝ => f (x+s • y)) (dot y (g (x+t • y))) t
  slope : ∀ x y t, HasDerivAt (fun s : ℝ => g (x+s • y)) (H (x+t • y) y) t
  cont : ∀ x y w, Continuous (fun t : ℝ => H (x+t • y) w)
  symm : ∀ x y w, dot y (H x w) = dot w (H x y)
  nn : 0 ≤ D
  bound : ∀ x y, ‖H x y‖ ≤ D*‖y‖

theorem Jet.val_cont (j : Jet f g H D) (x a : E) :
    Continuous (fun t : ℝ => f (x+t • a)) :=
  continuous_iff_continuousAt.mpr fun t => (j.value x a t).continuousAt

theorem Jet.grad_cont (j : Jet f g H D) (x a : E) :
    Continuous (fun t : ℝ => g (x+t • a)) :=
  continuous_iff_continuousAt.mpr fun t => (j.slope x a t).continuousAt

theorem Jet.lip (j : Jet f g H D) (x a : E) (t : ℝ) :
    ‖g (x+t • a)-g x‖ ≤ D*‖a‖*|t| := by
  have hh := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=fun s : ℝ => g (x+s • a)) (C:=D*‖a‖)
    (fun s _ => (j.slope x a s).differentiableAt)
    (fun s _ => by rw [(j.slope x a s).deriv]; exact j.bound _ _)
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [zero_smul,add_zero,sub_zero,Real.norm_eq_abs] using hh

theorem Jet.grad_bound (j : Jet f g H D) (x a : E) (t : ℝ) :
    ‖g (x+t • a)‖ ≤ ‖g x‖ + D*‖a‖*|t| := by
  have hh := norm_sub_norm_le (g (x+t • a)) (g x)
  linarith only [hh,j.lip x a t]

theorem Jet.energy (j : Jet f g H D) (x a : E) (t : ℝ) :
    f x - f (x+t • a) ≤ ‖a‖*(‖g x‖+D*‖a‖*|t|)*|t| := by
  let F (s : ℝ) := f (x+s • (t • a))
  have hm := exists_hasDerivAt_eq_slope F
    (fun s => dot (t • a) (g (x+s • (t • a)))) zero_lt_one
    (j.val_cont x _).continuousOn (fun s _ => j.value x _ s)
  obtain ⟨r,hr,he⟩ := hm
  simp only [F,zero_mul,one_mul,zero_smul,add_zero,sub_zero,div_one,smul_smul] at he
  have hb : |r*t| ≤ |t| := by
    rw [abs_mul,abs_of_pos hr.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hr.2.le
  have hh := dot_abs (t • a) (g (x+(r*t) • a))
  rw [he,norm_smul,Real.norm_eq_abs] at hh
  rw [← neg_sub]
  refine (neg_le_abs _).trans (hh.trans ?_)
  have hg := (j.grad_bound x a (r*t)).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hb (mul_nonneg j.nn (norm_nonneg a))) _)
  convert mul_le_mul_of_nonneg_left hg (show 0 ≤ |t| * ‖a‖ by positivity) using 1
  ring

theorem Jet.slow (j : Jet f g H D) (x a : E) :
    Slow (fun t : ℝ => g (x+t • a)) := by
  have h := j.nn
  refine ⟨j.grad_cont x a,‖g x‖+D*‖a‖,by positivity,fun t => (j.grad_bound x a t).trans ?_⟩
  rw [add_mul]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (glass_one _))
    (mul_le_mul_of_nonneg_left (glass_abs _) (by positivity))

theorem Jet.slow_h (j : Jet f g H D) (x a y : E) :
    Slow (fun t : ℝ => H (x+t • a) y) :=
  Slow.weak (j.cont x a y) (fun _ => j.bound _ _) (mul_nonneg j.nn (norm_nonneg _))

end Exciton.Glaze
