module

public import Exciton.LedgeFirst

/-! A second difference on a fixed contour gains two factors of inverse square root volume. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R) (hg : Shape g M δ R) (hh : Shape h M δ R)
    (hf₀ : 0 < f 0) (hg₀ : 0 < g 0) (hh₀ : 0 < h 0)
    (hc : 0 < c) (hc' : c ≤ 1/100) (hu : 0 < u) (hu' : u ≤ 1/100)
    (ha : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ c)
    (hb : ∀ z, ‖z‖ ≤ 2 → |height h z-height f z| ≤ c)
    (hp : ∀ z, ‖z‖ ≤ 2 → |height g z+height h z-2*height f z| ≤ u)
include hf hg hh hf₀ hg₀ hh₀ hc hc' hu hu' ha hb hp

theorem paired_ratio (hy : |y| ≤ 1) :
    let x := hf.center
    ‖twice f g h f (g x/f x) (h x/f x) (x+y*Complex.I) / f x‖ ≤
      (68*u+65536*c^2/M)*bell (M/4/4) y := by
  let x := hf.center
  let z := (x:ℂ)+y*Complex.I
  let D := twice f g h f (g x/f x) (h x/f x)
  have hs : ‖(y:ℂ)*Complex.I‖ ≤ 1 := (imag_size y).le.trans hy
  have hz : ‖z‖ ≤ 2 := disk_shift hf.central hs
  have hv := hf.ratio_pair hg hh hf₀ hg₀ hh₀ hf.central hu hu' hp hs
  have hx : ‖D z/f z‖ ≤ 34*u+(32*c*|y|)^2 := by
    rw [← imag_size]
    exact twice_norm (hf.nonzero hz) (by rw [div_self (hf.nonzero hz)]; exact hv)
      (hf.ratio_move hg hf.central hc hc' ha hs) (hf.ratio_move hh hf.central hc hc' hb hs)
  change ‖D z/f x‖ ≤ _
  rw [← div_mul_div_cancel₀ (hf.nonzero hz),norm_mul]
  refine (mul_le_mul hx (hf.inner_norm hf.central hf.derivative_zero hy)
    (norm_nonneg _) (by positivity)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (bell_flat (div_pos hf.positive (by norm_num : (0:ℝ)<4)) y) hu.le
  have h₂ := mul_le_mul_of_nonneg_left (bell_sq hf.positive y) (sq_nonneg c)
  rw [mul_pow,mul_pow,sq_abs]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

theorem paired_arc (hn : 128*(1+Real.pi*R) ≤ δ*M)
    (htail : (4*(Real.pi*R)+1)*Real.exp (-M/12) ≤ u*area M (Real.pi*R)) :
    let b := Real.pi*R
    ‖1-(arc g b 0/arc f b 0)*(arc h b 0/arc f b 0)‖ ≤
      2*(4*(68*u+65536*c^2/M)+9*u)+(2*(4*(512*c/Real.sqrt M)+3*u))^2 := by
  let b := Real.pi*R
  let p := g hf.center/f hf.center
  let q := h hf.center/f hf.center
  let A := fun F : ℂ → ℂ => arc F b 0 / arc f b 0
  let D := twice f g h f p q
  have h₁ := hf.ratio_top hg hf.central hc' ha
  have h₂ := hf.ratio_top hh hf.central hc' hb
  have h₃ := ((hf.cross_guard hf).sub (hf.cross_guard hh) h₁).sub
    ((hf.cross_guard hg).sub (hf.cross_guard hf) h₁) h₂
  have hm := hf.positive
  have ht := hf.guarded_small h₃ hn htail hu.le
    (show 0 ≤ 68*u+65536*c^2/M by positivity)
    (fun _ hy => hf.paired_ratio hg hh hf₀ hg₀ hh₀ hc hc' hu hu' ha hb hp hy)
  have he : 1-A g*A h = A D-(A g-p)*(A h-q) := by
    unfold A D
    rw [twice_arc hf.smooth hg.smooth hh.smooth hf.smooth,sub_div,sub_div,mul_div_assoc,mul_div_assoc,
      sub_div,mul_div_cancel_right₀ _ (hf.arc_ne hn),div_self (hf.arc_ne hn)]
    ring
  change ‖1-A g*A h‖ ≤ _
  rw [he]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [show (1:ℝ)+2*1+2*(1+2*1) = 9 by norm_num] at ht
    exact ht
  rw [norm_mul,sq]
  exact mul_le_mul (hf.first_arc hg hn htail hu.le hc hc' ha)
    (hf.first_arc hh hn htail hu.le hc hc' hb) (norm_nonneg _) (by positivity)

end Shape

end Exciton.Glide
