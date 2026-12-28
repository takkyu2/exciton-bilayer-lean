module

public import Exciton.GlideAround
public import Exciton.GlideLog

/-! Uniform quadratic remainder after cancellation of the linear term. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem real_ne (hx : |x| ≤ 1/4) : f x ≠ 0 :=
  hf.nonzero (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)

theorem centered_log (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    ∃ L : ℂ → ℂ, (∀ z, ‖z‖ ≤ 1 → ‖L z‖ ≤ 32*δ*M*‖z‖^2) ∧
      ∀ z, ‖z‖ ≤ 1 → f (x+z) / f x = Complex.exp (M*z^2/4 + L z) := by
  have hh : ∀ z ∈ ball (0:ℂ) (3/2), ‖(x:ℂ)+z‖ ≤ 2 := by
    intro z hz
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    rw [Metric.mem_ball,dist_zero_right] at hz
    linarith
  have hn := hf.real_ne hx
  have hq : Differentiable ℂ (around f M x) := by
    unfold around turn
    exact (((hf.smooth.comp (differentiable_const (x:ℂ) |>.add differentiable_id)).div_const _).div
      (by fun_prop) fun _ => Complex.exp_ne_zero _)
  obtain ⟨L,h₀,hd,hL⟩ := log_disk (by norm_num : (0:ℝ) < 3/2) hq.differentiableOn
    (fun z hz => div_ne_zero (div_ne_zero (hf.nonzero (hh z hz)) hn) (Complex.exp_ne_zero _))
    (by simp [around,turn,hn])
  have hz₀ : (0:ℂ) ∈ ball (0:ℂ) (3/2) := by norm_num
  have he : deriv L 0 = -(M*x/2:ℂ) := by
    have ht := (hd.differentiableAt (isOpen_ball.mem_nhds hz₀)).hasDerivAt.cexp
    rw [h₀,Complex.exp_zero,one_mul] at ht
    apply (ht.congr_of_eventuallyEq _).unique (slope_around ha hn M)
    filter_upwards [isOpen_ball.mem_nhds hz₀] with z hz
    exact (hL z hz).symm
  have hp := hf.positive
  have hδ := hf.accuracy
  have hmax : ∀ z ∈ ball (0:ℂ) (3/2), (L z).re ≤ 2*δ*M := by
    intro z hz
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp,hL z hz,ratio_gauss,norm_div]
    have hu := (hf.estimate _ (hh z hz)).2
    have hl := (hf.estimate x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)).1
    refine (div_le_div_of_nonneg_right hu (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hl).trans ?_)
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith
  have hb := difference_bound (by positivity : 0 < 2*δ*M) hd h₀ hmax
  refine ⟨fun z => L z - z*deriv L 0, fun z hz => (hb z hz).trans (by linarith), ?_⟩
  intro z hz
  have hzb : z ∈ ball (0:ℂ) (3/2) := by rw [Metric.mem_ball,dist_zero_right]; linarith
  have ht := hL z hzb
  rw [around] at ht
  rw [← (eq_div_iff (show turn M x z ≠ 0 from Complex.exp_ne_zero _)).mp ht,turn,
    ← Complex.exp_add,he]
  congr 1
  ring

end Shape

end Glide

end Exciton
