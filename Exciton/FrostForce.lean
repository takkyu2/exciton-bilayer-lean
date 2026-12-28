module

public import Exciton.FrostTail

/-! The differentiated integrands for the mass and the first derivative of the action. -/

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

def flow (f : E → ℝ) (g : E → E) (a x : E) (t : ℝ) :=
  grain f a x t • g (x+t • a)

def loss (f : E → ℝ) (g : E → E) (a x y : E) (t : ℝ) :=
  -dot y (flow f g a x t)

def liftH (g : E → E) (H : E → E →ₗ[ℝ] E) (w y : E) :=
  H w y - dot y (g w) • g w

def drag (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (a x y : E) (t : ℝ) :=
  grain f a x t • liftH g H (x+t • a) y

def push (f : E → ℝ) (g : E → E) (a x : E) := ∫ t, flow f g a x t

def force (f : E → ℝ) (g : E → E) (a x : E) := (mass f a x)⁻¹ • push f g a x

def reaction (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (a x y : E) :=
  (mass f a x)⁻¹ • (∫ t, drag f g H a x y t) +
    dot y (force f g a x) • force f g a x

theorem liftH_bound (j : Jet f g H D) {N : ℝ} (hg : ‖g w‖ ≤ N*glass t) (y : E) :
    ‖liftH g H w y‖ ≤ (D+N^2)*‖y‖*glass t^2 := by
  have h := j.nn
  have hm := pow_le_pow_left₀ (norm_nonneg _) hg 2
  rw [mul_pow] at hm
  have hh := mul_le_mul_of_nonneg_left hm (norm_nonneg y)
  unfold liftH
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hs : 1 ≤ glass t^2 := (glass_one t).trans (glass_sq t)
  have h₁ := le_mul_of_one_le_right (show 0 ≤ D*‖y‖ by positivity) hs
  linarith only [hh,h₁,j.bound w y,mul_le_mul_of_nonneg_right
    (dot_abs y (g w)) (norm_nonneg (g w))]

theorem Jet.hold (j : Jet f g H D) (x a : E) (t : ℝ) :
    HasDerivAt (grain f a x) (-(grain f a x t*(t+dot a (g (x+t • a))))) t := by
  have hh := ((((hasDerivAt_id' t).fun_pow 2).fun_neg.div_const 2).fun_sub (j.value x a t)).exp
  unfold grain
  convert hh using 1
  ring

theorem Jet.flow_cont (j : Jet f g H D) (a x : E) : Continuous (flow f g a x) :=
  (j.grain_cont a x).smul (j.grad_cont x a)

theorem Mild.flow_int (j : Mild f g H D a) (x : E) : Integrable (flow f g a x) :=
  (j.tail x).integrable (j.slow x a)

theorem Jet.transpose (x a y : E) (t s : ℝ) :
    x+s • y+t • a = x+t • a+s • y := by abel

theorem Jet.grain_deriv (j : Jet f g H D) (a x y : E) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => grain f a (x+r • y) t) (loss f g a (x+s • y) y t) s := by
  have hh := ((hasDerivAt_const s (-(t^2)/2)).fun_sub (j.value (x+t • a) y s)).exp
  simp only [grain,loss,flow,map_smul,smul_eq_mul,transpose x a y t]
  convert hh using 1
  ring

theorem Jet.flow_deriv (j : Jet f g H D) (a x y : E) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => flow f g a (x+r • y) t) (drag f g H a (x+s • y) y t) s := by
  have hh : HasDerivAt (fun r : ℝ => g (x+r • y+t • a)) (H (x+s • y+t • a) y) s := by
    simp only [transpose x a y t]
    exact j.slope _ _ _
  have ht := (j.grain_deriv a x y s t).fun_smul hh
  rw [drag,liftH,smul_sub,smul_smul,sub_eq_add_neg]
  simpa only [flow,loss,map_smul,smul_eq_mul,neg_smul] using ht

variable [FiniteDimensional ℝ E]

theorem Jet.drag_cont (j : Jet f g H D) (a x y : E) : Continuous (drag f g H a x y) :=
  (j.grain_cont a x).smul ((j.cont x a y).sub
    (((dot y).continuous_of_finiteDimensional.comp (j.grad_cont x a)).smul (j.grad_cont x a)))

theorem Mild.drag_int (j : Mild f g H D a) (x y : E) : Integrable (drag f g H a x y) := by
  obtain ⟨N,_,hN⟩ := (j.slow x a).bound
  exact (j.tail x).envelope ((j.cont x a y).sub
    (((dot y).continuous_of_finiteDimensional.comp (j.grad_cont x a)).smul (j.grad_cont x a)))
     (fun t => liftH_bound j.toJet (hN t) y)

end Exciton.Glaze
