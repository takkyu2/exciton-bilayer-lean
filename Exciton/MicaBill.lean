module

public import Exciton.MicaJoint

/-! The quadratic form that pays for fluctuations in the directions still to integrate. -/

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

def bill (H : E → E →ₗ[ℝ] E) (b : E → E) (h : E → ℝ) (y x : E) :=
  ‖y‖^2 + dot y (H x y) + 2 * dot y (b x) + h x

def reserve (f : E → ℝ) (a : E) (r h : E → ℝ) (x : E) :=
  watch f a h x - scatter (post f a x) (fun t => r (x+t • a)) (fun t => r (x+t • a))

def tally (g : E → E) (a x : E) (t : ℝ) := t + dot a (g (x+t • a))

theorem Jet.tangent_bill (j : Jet f g H D) (ha : ‖a‖ = 1) (hy : dot a y = 0)
    (b : E → E) (h : E → ℝ) (x : E) (u : ℝ) :
    bill H b h (y+u • a) x = bill H b h y x + 2*u*dot a (coupled H b y x) +
      u^2*(1+dot a (H x a)) := by
  have hh : inner ℝ y a = 0 := (dot_swap y a).trans hy
  simp only [bill,coupled,norm_add_sq_real,norm_smul,Real.norm_eq_abs,ha,mul_one,
    sq_abs,real_inner_smul_right,hh,map_add,map_smul,smul_eq_mul]
  have he (z : E) : dot (y+u • a) z = dot y z + u*dot a z := by
    rw [dot_swap,map_add,map_smul,smul_eq_mul,dot_swap z,dot_swap z]
  simp only [he,j.symm x y a]
  ring

variable [FiniteDimensional ℝ E]

theorem Mild.tilted (j : Mild f g H D a) (x : E) : Tilt (post f a x) (tally g a x) := by
  refine ⟨j.posterior x,fun t => ?_,(j.post_tail x).joint
    (Slow.param.plus ((j.slow x a).test (dot a))) Slow.param⟩
  unfold post tally
  convert (j.hold x a t).const_mul (mass f a x)⁻¹ using 1
  ring

omit [FiniteDimensional ℝ E] in
theorem Mild.tally_up (j : Mild f g H D a) (x : E) :
    ∀ t : ℝ, 0 < 1+dot a (H (x+t • a) a) := by
  intro t
  have h := (dot_abs a (H (x+t • a) a)).trans
    (mul_le_mul_of_nonneg_left (j.bound _ _) (norm_nonneg _))
  linarith only [j.small,(abs_le.mp h).1]

theorem Mild.tally_deriv (j : Mild f g H D a) (x : E) (t : ℝ) :
    HasDerivAt (tally g a x) (1+dot a (H (x+t • a) a)) t :=
  (hasDerivAt_id' t).fun_add (linear_deriv (j.slope x a t) (dot a))

theorem Mild.tally_mono (j : Mild f g H D a) (x : E) : StrictMono (tally g a x) :=
  strictMono_of_deriv_pos fun t => by rw [(j.tally_deriv x t).deriv]; exact j.tally_up x t

omit [FiniteDimensional ℝ E] in
theorem Quiet.fixed (d : ℝ) : Quiet (fun _ : E => d) :=
  ⟨fun _ _ => continuous_const,‖d‖,norm_nonneg _,fun _ => le_rfl⟩

omit [FiniteDimensional ℝ E] in
theorem Jet.quiet_bill (j : Jet f g H D) (hb : Quiet b) (hh : Quiet h) (y : E) :
    Quiet (bill H b h y) := by
  have hj : Quiet (fun x => H x y) :=
    ⟨fun x z => j.cont x z y,D*‖y‖,mul_nonneg j.nn (norm_nonneg _),fun _ => j.bound _ _⟩
  exact (((Quiet.fixed _).plus (hj.test y)).plus ((Quiet.fixed _).prod (hb.test y))).plus hh

end Exciton.Glaze
