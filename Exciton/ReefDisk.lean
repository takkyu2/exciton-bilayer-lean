module

public import Exciton.ReefReflect

/-! A Lipschitz bound on the complex difference of normalized log profiles. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem disk_compare (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hx : |x| ≤ 1/4) (hc : 0 < c)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → |height g z - height f z| ≤ c)
    (hw : ‖w‖ ≤ 1) :
    ∃ l : ℂ, ‖l‖ ≤ 8*c*‖w‖ ∧ g (x+w)/g x = Complex.exp l * (f (x+w)/f x) := by
  let H (z : ℂ) := g (x+z)/f (x+z) / (g x/f x)
  have hh : ∀ z ∈ ball (0:ℂ) (3/2), ‖(x:ℂ)+z‖ ≤ 2 := by
    intro z hz
    apply (norm_add_le ..).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    rw [Metric.mem_ball,dist_zero_right] at hz
    linarith
  have hp := div_ne_zero (hg.real_ne hx) (hf.real_ne hx)
  have hd : DifferentiableOn ℂ H (ball 0 (3/2)) := by
    have hl : Differentiable ℂ (fun z : ℂ => (x:ℂ)+z) := by fun_prop
    exact (((hg.smooth.comp hl).differentiableOn.div
      (hf.smooth.comp hl).differentiableOn fun z hz =>
        hf.nonzero (hh z hz)).div_const _)
  obtain ⟨L,h₀,hL,he⟩ := log_disk (by norm_num : (0:ℝ) < 3/2) hd
    (fun z hz => div_ne_zero (div_ne_zero (hg.nonzero (hh z hz)) (hf.nonzero (hh z hz))) hp)
    (by simp [H,hp])
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) (3/2)) :
      (L z).re = (height g (x+z)-height f (x+z)) - (height g x-height f x) := by
    unfold H at he
    rw [← Real.log_exp (L z).re,← Complex.norm_exp,he z hz,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (div_ne_zero (hg.nonzero (hh z hz))
        (hf.nonzero (hh z hz)))) (norm_ne_zero_iff.mpr hp),
      norm_div,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (hg.nonzero (hh z hz)))
        (norm_ne_zero_iff.mpr (hf.nonzero (hh z hz))),
      Real.log_div (norm_ne_zero_iff.mpr (hg.real_ne hx)) (norm_ne_zero_iff.mpr (hf.real_ne hx))]
    rfl
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) (3/2)) : (L z).re ≤ 2*c := by
    rw [hn z hz]
    linarith [(abs_le.mp (hb _ (hh z hz))).2,
      (abs_le.mp (hb x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith))).1]
  have hz : w ∈ ball (0:ℂ) (3/2) := by rw [mem_ball_zero_iff]; linarith
  refine ⟨L w,(Complex.borelCaratheodory_zero (show 0 < 2*c by positivity)
    hL hm (by norm_num) hz h₀).trans ?_,?_⟩
  · rw [div_le_iff₀ (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left hw (show 0 ≤ c*‖w‖ by positivity)]
  rw [he _ hz]
  have hf₁ := hf.real_ne hx
  have hf₂ := hf.nonzero (hh _ hz)
  unfold H
  field_simp

end Exciton.Glide
