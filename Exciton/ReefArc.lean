module

public import Exciton.ReefPoint

/-! Integrate the difference at a common source and include both contour ends. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

theorem compare_arcs (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hr : Reflected f) (hs : Reflected g) (hx : |x| ≤ 1/4) (hc : 0 < c)
    (hv : ∀ z : ℂ, ‖z‖ ≤ 2 → |height g z - height f z| ≤ c)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ‖arc g (Real.pi*R) 0/g x - arc f (Real.pi*R) 0/f x‖ ≤
      (512*c+128*δ)/Real.sqrt M * area M (Real.pi*R) := by
  let b := Real.pi*R
  let a := 128*c/Real.sqrt M
  let e := Real.exp (-M/12)
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hp := hf.positive
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 1 ≤ b := hf.arc_radius
  have h₁ := hf.guard hf.self hf.smooth
  have h₂ := hg.guard hg.self hg.smooth
  let d (y : ℝ) := g (x+y*Complex.I)/g x - f (x+y*Complex.I)/f x
  have hd (y : ℝ) (hy : |y| ≤ b) : ‖d y‖ ≤ a*bell (M/4/4) y + 2*e := by
    rcases le_total |y| 1 with h|h
    · exact (compare_vertical hf hg hr hs hx hc hv h).trans (le_add_of_nonneg_right (by positivity))
    apply (norm_sub_le ..).trans
    exact (add_le_add (h₂.outer x y hx h hy) (h₁.outer x y hx h hy)).trans
      (by unfold e; linarith only [mul_nonneg ha (bell_pos (M/4/4) y).le])
  have h₃ : ‖arc g b x/g x - arc f b x/f x‖ ≤ a*area (M/4/4) b + (b - -b)*(2*e) := by
    have ht := hf.smooth.continuous
    have hu := hg.smooth.continuous
    have hl : Continuous (fun y => a*bell (M/4/4) y) := continuous_const.mul (bell_smooth _)
    rw [arc,arc,← intervalIntegral.integral_div,← intervalIntegral.integral_div,
      ← intervalIntegral.integral_sub
        ((show Continuous (fun y : ℝ => g (x+y*Complex.I)/g x) by fun_prop).intervalIntegrable ..)
        ((show Continuous (fun y : ℝ => f (x+y*Complex.I)/f x) by fun_prop).intervalIntegrable ..)]
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall (fun y h => hd y (abs_le.mpr ⟨h.1.le,h.2⟩)))
      ((hl.add continuous_const).intervalIntegrable ..)).trans_eq ?_
    rw [intervalIntegral.integral_add (hl.intervalIntegrable ..) intervalIntegrable_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul]
    rfl
  have h₄ := h₁.margin x hx
  have h₅ := h₂.margin x hx
  rw [sub_div,one_mul] at h₄ h₅
  have hm := mul_le_mul_of_nonneg_left (wide_twice M hb) ha
  have ht : (4*b+1)*e ≤ 64*δ/Real.sqrt M*area M b := by
    apply (Glide.margin hp hb hf.accuracy hn).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left
      (by have := hf.accuracy; positivity) (by positivity) (Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith [hf.room hn]⟩))
      (area_pos hp hb).le
  have hw := norm_sub_le_norm_sub_add_norm_sub (arc g b 0/g x) (arc g b x/g x) (arc f b 0/f x)
  rw [norm_sub_rev (arc g b 0/g x) (arc g b x/g x)] at hw
  refine hw.trans ((add_le_add h₅ ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₃ h₄))).trans ?_)
  change e + (_ + e) ≤ _
  rw [add_div]
  unfold a at *
  simp only [div_eq_mul_inv] at hm ht ⊢
  change _ ≤ _ * area M b
  linarith only [ht,hm,mul_nonneg (show 0 ≤ b by linarith only [hb]) he]

end Exciton.Glide
