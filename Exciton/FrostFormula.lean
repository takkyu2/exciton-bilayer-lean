module

public import Exciton.FrostGradient

/-! The posterior covariance in the actual second derivative and its symmetry. -/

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

theorem normalize_test {U : ℝ → E} {p : ℝ → ℝ} {m : ℝ}
    (T : E →ₗ[ℝ] ℝ) (h : Integrable (fun t => p t • U t)) :
    T (m • (∫ t, p t • U t)) = Expect (fun t => m*p t) (fun t => T (U t)) := by
  have hh : (∫ t, T (p t • U t)) = T (∫ t, p t • U t) :=
    (LinearMap.toContinuousLinearMap T).integral_comp_comm h
  rw [map_smul,smul_eq_mul,← hh]
  simp only [map_smul,smul_eq_mul,Expect,mul_assoc,integral_const_mul]

theorem Mild.force_avg (j : Mild f g H D a) (x : E) (T : E →ₗ[ℝ] ℝ) :
    T (force f g a x) = Expect (post f a x) (fun t => T (g (x+t • a))) :=
  normalize_test (p:=grain f a x) (U:=fun t => g (x+t • a)) T (j.flow_int x)

theorem Mild.hess_avg (j : Mild f g H D a) (x y : E) (T : E →ₗ[ℝ] ℝ) :
    T (response j x y) =
      Expect (post f a x) (fun t => T (H (x+t • a) y)) -
      scatter (post f a x) (fun t => dot y (g (x+t • a))) (fun t => T (g (x+t • a))) := by
  have hs : T ((mass f a x)⁻¹ • (∫ t, drag f g H a x y t)) =
      Expect (post f a x) (fun t => T (liftH g H (x+t • a) y)) :=
    normalize_test (p:=grain f a x) (U:=fun t => liftH g H (x+t • a) y) T (j.drag_int x y)
  have hm := (j.post_tail x).joint ((j.slow x a).test (dot y)) ((j.slow x a).test T)
  have hh : FiniteMean (post f a x) (fun t => T (H (x+t • a) y)) :=
    (j.post_tail x).integrable ((j.slow_h x a y).test T)
  rw [response_apply,reaction,map_add,hs,map_smul,smul_eq_mul,j.force_avg,j.force_avg]
  simp only [liftH,map_sub,map_smul,smul_eq_mul]
  rw [expect_minus hh hm.prod,scatter]
  ring

theorem scatter_swap (p f g : ℝ → ℝ) : scatter p f g = scatter p g f := by
  unfold scatter
  simp only [mul_comm]

theorem Mild.symmetric (j : Mild f g H D a) (x y w : E) :
    dot y (response j x w) = dot w (response j x y) := by
  rw [j.hess_avg,j.hess_avg,scatter_swap]
  simp only [j.symm _ y w]

theorem Mild.output (j : Mild f g H D a) (hK : 0 ≤ K)
    (h : ∀ x y, ‖response j x y‖ ≤ K*‖y‖) :
    Jet (smooth f a) (force f g a) (response j) K := by
  refine ⟨j.smooth_derivative,fun x y t => ?_,fun x y w => ?_,j.symmetric,hK,h⟩
  · rw [response_apply]
    exact j.force_derivative x y t
  simp only [response_apply]
  exact j.reaction_cont x y w

end Exciton.Glaze
