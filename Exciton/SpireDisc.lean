module

public import Exciton.SpireRise

/-! A mixed difference of logarithmic moduli from the action on the source disk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}


theorem variation (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hx : |x| ≤ 1/4) (hy : |y| ≤ 1/4) (hc : 0 < c)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → |height g z - height f z| ≤ c) :
    |(height g y - height f y) - (height g x - height f x)| ≤ 4*c*|y-x| := by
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
  have hyx : |y-x| ≤ 1/2 := by linarith [abs_sub y x]
  have hw : ‖(↑(y-x) : ℂ)‖ = |y-x| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hz : (↑(y-x) : ℂ) ∈ ball (0:ℂ) (3/2) := by
    rw [mem_ball_zero_iff,hw]; linarith
  have hh' := (Complex.abs_re_le_norm _).trans
    (Complex.borelCaratheodory_zero (show 0 < 2*c by positivity) hL hm (by norm_num) hz h₀)
  rw [hn _ hz,show (x:ℂ)+↑(y-x) = y by simp,hw] at hh'
  refine hh'.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith [mul_le_mul_of_nonneg_left hyx (show 0 ≤ 4*c*|y-x| by positivity)]

end Glide

end Exciton
