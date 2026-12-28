module

public import Exciton.LedgeMove
public import Exciton.LedgeGuard

/-! Opposite changes cancel inside the analytic disk without choosing a logarithm across different volumes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem Shape.ratio_pair (hf : Shape f M δ R) (hg : Shape g M δ R) (hh : Shape h M δ R)
    (hf₀ : 0 < f 0) (hg₀ : 0 < g 0) (hh₀ : 0 < h 0)
    (hx : |x| ≤ 1/4) (hc : 0 < c) (hc' : c ≤ 1/100)
    (hb : ∀ z, ‖z‖ ≤ 2 → |height g z+height h z-2*height f z| ≤ c)
    (hz : ‖z‖ ≤ 1) :
    ‖1-(g (x+z)/f (x+z))*(h (x+z)/f (x+z))‖ ≤ 34*c := by
  let F := fun z => translatedRatio f g x z * translatedRatio f h x z
  have hn (u : ℂ) (hu : u ∈ ball (0:ℂ) (3/2)) : F u ≠ 0 := by
    have ht := shift_large hx hu
    exact mul_ne_zero (div_ne_zero (hg.nonzero ht) (hf.nonzero ht))
      (div_ne_zero (hh.nonzero ht) (hf.nonzero ht))
  have hl (u : ℂ) (hu : u ∈ ball (0:ℂ) (3/2)) : |logMass (F u)| ≤ c := by
    have ht := shift_large hx hu
    have h₁ := hf.nonzero ht
    have h₂ := hg.nonzero ht
    have h₃ := hh.nonzero ht
    unfold F translatedRatio
    rw [mass_mul (div_ne_zero h₂ h₁) (div_ne_zero h₃ h₁),mass_div h₂ h₁,mass_div h₃ h₁]
    convert hb _ ht using 2
    unfold logMass height
    ring
  have hp : 0 < F 0 := by
    simp only [F,translatedRatio,add_zero]
    exact mul_pos (div_pos (hg.on_real hg₀ hx) (hf.on_real hf₀ hx))
      (div_pos (hh.on_real hh₀ hx) (hf.on_real hf₀ hx))
  have ha := anchored_ratio hc hc' ((hf.translatedRatio_diff hg hx).mul (hf.translatedRatio_diff hh hx)) hn hl hz
  have ht := mass_control hp (hl 0 (mem_ball_self (by norm_num))) (by linarith)
  change ‖1-F z‖ ≤ _
  rw [norm_sub_rev]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F 0) _).trans (by
    change ‖F z-F 0‖ ≤ _ at ha
    nlinarith)

theorem Shape.cross_guard (hf : Shape f M δ R) (hg : Shape g M δ R) : Guard f g M R 1 := by
  have hp := hf.positive
  have ht := hg.guard hg.self hg.smooth
  have hh (x : ℝ) (hx : |x| ≤ 1/4) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (-M/10)) :
      ‖z/f x‖ ≤ 1*Real.exp (-M/12) := by
    rw [norm_div,one_mul]
    refine (div_le_div_of_nonneg_right hz (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        (hf.floor_simple hx)).trans ?_)
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hf.small]
  refine ⟨zero_le_one,ht.smooth,fun x y hx hy hu => hh x hx _ ?_,
    fun x hx => hh x hx _ (hg.shift_small hg.self hg.smooth hx)⟩
  exact hg.tail _ (by simpa using hx) (by simpa using hy) (by simpa using hu)

end Exciton.Glide
