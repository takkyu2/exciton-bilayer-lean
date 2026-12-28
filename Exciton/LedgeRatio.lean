module

public import Exciton.SpireDisc
public import Exciton.NacreArc
public import Exciton.NacreReal

/-! A real logarithmic bound on a disk controls complex ratios around any central point. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def logMass (z : ℂ) := Real.log ‖z‖

theorem anchored_ratio (hc : 0 < c) (hc' : c ≤ 1/100)
    (hd : DifferentiableOn ℂ f (ball 0 (3/2)))
    (hn : ∀ z ∈ ball (0:ℂ) (3/2), f z ≠ 0)
    (hl : ∀ z ∈ ball (0:ℂ) (3/2), |logMass (f z)| ≤ c)
    (hz : ‖z‖ ≤ 1) : ‖f z - f 0‖ ≤ 32*c*‖z‖ := by
  have h := mem_ball_self (show (0:ℝ) < 3/2 by norm_num) (x:=(0:ℂ))
  have hp := hn _ h
  obtain ⟨L,h₀,hL,he⟩ := log_disk (by norm_num : (0:ℝ) < 3/2) (hd.div_const (f 0))
    (fun z hz => div_ne_zero (hn z hz) hp) (div_self hp)
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) (3/2)) : (L z).re ≤ 2*c := by
    rw [← Real.log_exp (L z).re,← Complex.norm_exp,he z hz,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (hn z hz)) (norm_ne_zero_iff.mpr hp)]
    unfold logMass at hl
    linarith [(abs_le.mp (hl _ h)).1,(abs_le.mp (hl _ hz)).2]
  have hb : z ∈ ball (0:ℂ) (3/2) := by rw [mem_ball_zero_iff]; linarith
  have hh := Complex.borelCaratheodory_zero (show 0 < 2*c by positivity) hL hm (by norm_num) hb h₀
  have hu : ‖L z‖ ≤ 8*c*‖z‖ := hh.trans ((div_le_iff₀ (by linarith)).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left hz (show 0 ≤ 8*c*‖z‖ by positivity)]))
  have hv := Complex.norm_exp_sub_one_le (hu.trans (by nlinarith : 8*c*‖z‖ ≤ 1))
  have hs : ‖f 0‖ ≤ 2 := by
    have hh := hl _ h
    unfold logMass at hh
    have he₀ := Real.abs_exp_sub_one_le (hh.trans (by linarith))
    rw [Real.exp_log (norm_pos_iff.mpr hp)] at he₀
    linarith [(abs_le.mp he₀).2]
  rw [he z hb] at hv
  have ht := mul_le_mul hv hs (norm_nonneg _) (by positivity)
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ hp,one_mul] at ht
  linarith

end Exciton.Glide
