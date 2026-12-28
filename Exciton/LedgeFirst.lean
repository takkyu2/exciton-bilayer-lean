module

public import Exciton.LedgeProduct

/-! A first difference on a common contour with an independently chosen mesh step. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem Shape.ratio_top (hf : Shape f M δ R) (hg : Shape g M δ R) (hx : |x| ≤ 1/4)
    (hc : c ≤ 1/100) (hb : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ c) :
    ‖g x/f x‖ ≤ 2 := by
  have hh := hb x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
  change |logMass (g x)-logMass (f x)| ≤ c at hh
  rw [← mass_div (hg.real_ne hx) (hf.real_ne hx),logMass] at hh
  have he := Real.abs_exp_sub_one_le (hh.trans (by linarith))
  rw [Real.exp_log (norm_pos_iff.mpr (div_ne_zero (hg.real_ne hx) (hf.real_ne hx)))] at he
  linarith [(abs_le.mp he).2]

theorem Shape.first_ratio (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hc : 0 < c) (hc' : c ≤ 1/100) (hb : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ c)
    (hy : |y| ≤ 1) :
    let x := hf.center
    ‖remainder g f (g x/f x) (x+y*Complex.I) / f x‖ ≤
      (512*c/Real.sqrt M) * bell (M/4/4) y := by
  let x := hf.center
  let z := (x:ℂ)+y*Complex.I
  have hz : ‖(y:ℂ)*Complex.I‖ ≤ 1 := (imag_size y).le.trans hy
  have hne := hf.nonzero (disk_shift hf.central hz)
  have he : (g z-g x/f x*f z)/f x =
      (g z/f z-g x/f x)*(f z/f x) := by
    rw [sub_mul,div_mul_div_cancel₀ hne,sub_div,mul_div_assoc]
  have ht := hf.ratio_move hg hf.central hc hc' hb hz
  rw [imag_size] at ht
  change ‖(g z-g x/f x*f z)/f x‖ ≤ _
  rw [he,norm_mul]
  exact (mul_le_mul ht (hf.inner_norm hf.central hf.derivative_zero hy) (norm_nonneg _) (by positivity)).trans
    (by convert mul_le_mul_of_nonneg_left (Shape.bell_grad hf.positive y)
          (show 0 ≤ 64*c by positivity) using 1 <;> ring)

theorem Shape.first_arc (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hn : 128*(1+Real.pi*R) ≤ δ*M)
    (htail : (4*(Real.pi*R)+1)*Real.exp (-M/12) ≤ u*area M (Real.pi*R)) (hu : 0 ≤ u)
    (hc : 0 < c) (hc' : c ≤ 1/100) (hb : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ c) :
    ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0 - g hf.center/f hf.center‖ ≤
      2*(4*(512*c/Real.sqrt M)+3*u) := by
  have hp := hf.positive
  have hg' := (hf.cross_guard hg).sub (hf.cross_guard hf) (hf.ratio_top hg hf.central hc' hb)
  have hh := hf.guarded_small hg' hn htail hu (show 0 ≤ 512*c/Real.sqrt M by positivity)
    (fun y hy => hf.first_ratio hg hc hc' hb hy)
  rw [arc_remainder hg.smooth hf.smooth,sub_div,mul_div_cancel_right₀ _ (hf.arc_ne hn)] at hh
  norm_num at hh
  exact hh

end Exciton.Glide
