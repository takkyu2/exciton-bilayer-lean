module

public import Exciton.FrostJet

/-! Gaussian domination uniform in a neighbourhood of each base point on each line. -/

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

def grain (f : E → ℝ) (a x : E) (t : ℝ) := Real.exp (-(t^2)/2-f (x+t • a))

def mass (f : E → ℝ) (a x : E) := ∫ t, grain f a x t

def post (f : E → ℝ) (a x : E) (t : ℝ) := (mass f a x)⁻¹ * grain f a x t

def smooth (f : E → ℝ) (a x : E) := -Real.log (mass f a x)

structure Mild (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (D : ℝ) (a : E) : Prop
    extends Jet f g H D where
  small : D*‖a‖^2 ≤ 1/4

theorem grain_pos (f : E → ℝ) (a x : E) (t : ℝ) : 0 < grain f a x t := Real.exp_pos _

theorem Jet.grain_cont (j : Jet f g H D) (a x : E) : Continuous (grain f a x) :=
  (((continuous_id.pow 2).neg.div_const 2).sub (j.val_cont x a)).rexp

theorem Mild.gauss (j : Mild f g H D a) (x : E) (t : ℝ) :
    |grain f a x t| ≤ Real.exp (-f x + 2*(‖a‖*‖g x‖)^2)*bell t := by
  rw [abs_of_pos (grain_pos ..),grain,bell,← Real.exp_add,Real.exp_le_exp]
  have hb := mul_le_mul_of_nonneg_right j.small (sq_nonneg |t|)
  have ht := sq_nonneg (4*(‖a‖*‖g x‖)-|t|)
  linarith only [j.energy x a t,hb,ht,sq_abs t]

theorem Mild.tail (j : Mild f g H D a) (x : E) : Tail (grain f a x) :=
  ⟨j.grain_cont _ _,_,(Real.exp_pos _).le,j.gauss x⟩

theorem Mild.mass_pos (j : Mild f g H D a) (x : E) : 0 < mass f a x :=
  integral_pos_of_integrable_nonneg_ne_zero (j.grain_cont a x) (j.tail x).finite
    (fun _ => (grain_pos ..).le) (grain_pos f a x 0).ne'

theorem Mild.posterior (j : Mild f g H D a) (x : E) : Law (post f a x) := by
  have h := j.mass_pos x
  refine ⟨fun t => mul_nonneg (by positivity) (grain_pos ..).le,
    (j.tail x).finite.const_mul _,?_⟩
  unfold post
  rw [integral_const_mul]
  exact inv_mul_cancel₀ h.ne'

theorem Mild.post_tail (j : Mild f g H D a) (x : E) : Tail (post f a x) := by
  obtain ⟨c,hc,h₁⟩ := (j.tail x).bound
  refine ⟨continuous_const.mul (j.grain_cont a x),|(mass f a x)⁻¹| * c,by positivity,fun t => ?_⟩
  rw [post,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₁ t) (abs_nonneg _)

theorem Jet.vicinity (j : Jet f g H D) (x y : E) (hs : |s| ≤ 1) :
    ‖g (x+s • y)‖ ≤ ‖g x‖+D*‖y‖ ∧
    -f (x+s • y) ≤ -f x+‖y‖*(‖g x‖+D*‖y‖) := by
  have h := j.nn
  have hu := mul_le_of_le_one_right (show 0 ≤ D*‖y‖ by positivity) hs
  refine ⟨(j.grad_bound x y s).trans (by linarith only [hu]),?_⟩
  have ht := mul_le_of_le_one_right (show 0 ≤ ‖y‖*(‖g x‖ + D*‖y‖*|s|) by positivity) hs
  linarith only [j.energy x y s,ht,mul_le_mul_of_nonneg_left hu (norm_nonneg y)]

theorem relabel (x y : E) (r s : ℝ) : x+s • y = x+r • y+(s-r) • y := by
  rw [sub_smul]
  abel

theorem Mild.local_bounds (j : Mild f g H D a) (x y : E) (r : ℝ) :
    ∃ K N : ℝ, 0 ≤ K ∧ 0 ≤ N ∧ ∀ s ∈ Metric.ball r 1, ∀ t : ℝ,
      |grain f a (x+s • y) t| ≤ K * bell t ∧
      ‖g (x+s • y+t • a)‖ ≤ N * glass t := by
  let w := x+r • y
  let A := ‖g w‖+D*‖y‖
  let R := -f w+‖y‖*A
  have h := j.nn
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨Real.exp (R+2*(‖a‖*A)^2),A+D*‖a‖,by positivity,by positivity,fun s hs t => ?_⟩
  rw [Metric.mem_ball,Real.dist_eq] at hs
  rw [relabel x y r s]
  obtain ⟨hg,hf⟩ := j.vicinity w y hs.le
  constructor
  · refine (j.gauss _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (bell_pos t).le)
    exact add_le_add hf (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) _) (by norm_num))
  refine (j.grad_bound _ _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hg.trans (le_mul_of_one_le_right ha (glass_one _)))
    (mul_le_mul_of_nonneg_left (glass_abs _) (by positivity))

end Exciton.Glaze
