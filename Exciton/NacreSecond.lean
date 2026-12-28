module

public import Exciton.NacrePair
public import Exciton.NacreFirst

/-! A price of order one over volume for the centered product. -/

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

variable (hg : Close f g M δ R) (hh : Close f h M δ R)
    (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (he : 0 ≤ ε) (hv : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖j z/f z-(g z/f z)*(h z/f z)‖ ≤ ε)

include hg hh dg dh he hv

theorem twice_main (hy : |y| ≤ 1) :
    let x := hf.center
    ‖twice f g h j (g x/f x) (h x/f x) (x+y*Complex.I) / f x‖ ≤
      (2*ε+256*δ^2/M)*bell (M/4/4) y := by
  let x := hf.center
  let z := (x:ℂ)+y*Complex.I
  let D := twice f g h j (g x/f x) (h x/f x)
  have hs : ‖(y:ℂ)*Complex.I‖ ≤ 1 := (imag_size y).le.trans hy
  have hz : ‖z‖ ≤ 2 := disk_shift hf.central hs
  have hx : ‖D z/f z‖ ≤ ε+(2*δ*|y|)^2 := by
    rw [← imag_size]
    exact twice_norm (hf.nonzero hz) (hv z hz) (hf.ratio_lip hg dg hf.central hs)
      (hf.ratio_lip hh dh hf.central hs)
  change ‖D z/f x‖ ≤ _
  rw [← div_mul_div_cancel₀ (hf.nonzero hz),norm_mul]
  refine (mul_le_mul hx (hf.inner_norm hf.central hf.derivative_zero hy)
    (norm_nonneg _) (by positivity)).trans ?_
  have ha := mul_le_mul_of_nonneg_left (bell_flat (div_pos hf.positive (by norm_num : (0:ℝ)<4)) y) he
  have hb := mul_le_mul_of_nonneg_left (bell_sq hf.positive y) (sq_nonneg δ)
  rw [mul_pow,sq_abs]
  simp only [div_eq_mul_inv] at ha hb ⊢
  linarith

theorem twice_integral (hj : Close f j M δ R) (dj : Differentiable ℂ j)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    let x := hf.center
    let b := Real.pi*R
    ‖arc (twice f g h j (g x/f x) (h x/f x)) b 0 / arc f b 0‖ ≤
      16*ε+3200*δ/M := by
  have hp := hf.positive
  have ht := hf.guarded (twice_guard hf hg hh hj dg dh dj) hn
    (show 0 ≤ 2*ε+256*δ^2/M by positivity)
    (fun _ hy => hf.twice_main hg hh dg dh he hv hy)
  refine ht.trans ?_
  have hd := hf.accuracy
  have hs := div_le_div_of_nonneg_right (show δ^2 ≤ δ by nlinarith [hf.small]) hp.le
  simp only [div_eq_mul_inv] at hs ⊢
  linarith

end Shape


end Glide

end Exciton
