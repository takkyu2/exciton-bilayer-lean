module

public import Exciton.SpireDisc
public import Exciton.NacreFirst

/-! Retain the linear term of the logarithm when the source need not be stationary. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem Shape.off_axis (hf : Shape f M δ R) (hx : |x| ≤ 1/4) :
    ∃ (d : ℂ) (L : ℂ → ℂ), (∀ z, ‖z‖ ≤ 1 → ‖L z‖ ≤ 32*δ*M*‖z‖^2) ∧
      ∀ z, ‖z‖ ≤ 1 → f (x+z) / f x = Complex.exp (M*z^2/4 + z*d + L z) := by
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
  refine ⟨(M*x/2 : ℂ)+deriv L 0,fun z => L z - z*deriv L 0, fun z hz => (hb z hz).trans (by linarith), ?_⟩
  intro z hz
  have hzb : z ∈ ball (0:ℂ) (3/2) := by rw [Metric.mem_ball,dist_zero_right]; linarith
  have ht := hL z hzb
  rw [around] at ht
  rw [← (eq_div_iff (show turn M x z ≠ 0 from Complex.exp_ne_zero _)).mp ht,turn,
    ← Complex.exp_add]
  congr 1
  ring


end Exciton.Glide
