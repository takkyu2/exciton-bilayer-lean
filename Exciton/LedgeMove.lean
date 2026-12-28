module

public import Exciton.LedgeRatio

/-! Central profile ratios and their products from bounds on the real parts alone. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem Shape.on_real (hf : Shape f M δ R) (h₀ : 0 < f 0) (hx : |x| ≤ 1/4) :
    0 < f x := by
  obtain ⟨hr,hi⟩ := hf.arc_positive (Complex.pos_iff.mp h₀).1
    (Complex.pos_iff.mp h₀).2.symm hx
  exact Complex.pos_iff.mpr ⟨hr,hi.symm⟩

theorem mass_div (hw : w ≠ 0) (hz : z ≠ 0) :
    logMass (w/z) = logMass w-logMass z := by
  rw [logMass,norm_div,Real.log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz)]
  rfl

theorem mass_mul (hw : w ≠ 0) (hz : z ≠ 0) :
    logMass (w*z) = logMass w+logMass z := by
  rw [logMass,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hz)]
  rfl

theorem of_pos (hz : 0 < z) : (‖z‖:ℂ) = z := by
  have he : (z.re:ℂ) = z := Complex.ext rfl (Complex.pos_iff.mp hz).2
  conv_lhs => rw [← he,Complex.norm_real,Real.norm_of_nonneg (Complex.pos_iff.mp hz).1.le]
  exact he

theorem mass_control (hz : 0 < z) (hl : |logMass z| ≤ c) (hc : c ≤ 1) :
    ‖z-1‖ ≤ 2*c := by
  have hh := Real.abs_exp_sub_one_le (hl.trans hc)
  unfold logMass at hh hl
  rw [Real.exp_log (norm_pos_iff.mpr hz.ne')] at hh
  rw [← of_pos hz,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hh.trans (by linarith)

theorem shift_large (hx : |x| ≤ 1/4) (hz : z ∈ ball (0:ℂ) (3/2)) : ‖(x:ℂ)+z‖ ≤ 2 := by
  apply (norm_add_le ..).trans
  rw [Complex.norm_real,Real.norm_eq_abs]
  rw [mem_ball_zero_iff] at hz
  linarith

def translatedRatio (f g : ℂ → ℂ) (x : ℝ) (z : ℂ) := g (x+z)/f (x+z)

theorem Shape.translatedRatio_diff (hf : Shape f M δ R) (hg : Shape g M δ R) (hx : |x| ≤ 1/4) :
    DifferentiableOn ℂ (translatedRatio f g x) (ball 0 (3/2)) := by
  have hl : Differentiable ℂ (fun z : ℂ => (x:ℂ)+z) := by fun_prop
  exact (hg.smooth.comp hl).differentiableOn.div (hf.smooth.comp hl).differentiableOn
    fun _ hz => hf.nonzero (shift_large hx hz)

theorem Shape.ratio_move (hf : Shape f M δ R) (hg : Shape g M δ R) (hx : |x| ≤ 1/4)
    (hc : 0 < c) (hc' : c ≤ 1/100)
    (hb : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ c)
    (hz : ‖z‖ ≤ 1) :
    ‖g (x+z)/f (x+z) - g x/f x‖ ≤ 32*c*‖z‖ := by
  have hh := anchored_ratio hc hc' (hf.translatedRatio_diff hg hx)
    (fun _ hu => div_ne_zero (hg.nonzero (shift_large hx hu)) (hf.nonzero (shift_large hx hu)))
    (fun u hu => by
      have ht := shift_large hx hu
      rw [translatedRatio,mass_div (hg.nonzero ht) (hf.nonzero ht)]
      exact hb _ ht) hz
  simpa only [translatedRatio,add_zero] using hh

end Exciton.Glide
