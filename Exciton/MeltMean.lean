module

public import Exciton.MeltSlope

/-! A finite symmetric drop gives a lower bound on the zero-twist curvature by the mean value theorem. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter Topology
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E} {m : ℕ}
    {U β b C d t s u v r : ℝ} {z : ℂ} {A B : E → ℝ}

theorem drop_derivative {f : ℝ → ℝ} {j : ℂ → ℂ}
    (hf : ∀ x : ℝ, HasDerivAt f (j x).re x) (hj : Differentiable ℂ j)
    (h₀ : (j 0).re = 0) (hz : 0 < f 0) (he : f (-t) = f t)
    (hp : 0 < C) (hv : 0 < v) (ht : 0 < t) (hr : t < 1/C)
    (hb : ∀ w, ‖w‖ ≤ 1/C → ‖j w‖ ≤ 3*C*f 0)
    (hs : 12*C^3*t ≤ v)
    (hd : f t+f (-t) ≤ (2-4*v*t^2)*f 0) :
    v*f 0 ≤ -(deriv j 0).re := by
  obtain ⟨x,hx,h⟩ := exists_deriv_eq_slope f ht
    (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).continuousOn
    (show Differentiable ℝ f from fun x => (hf x).differentiableAt).differentiableOn
  rw [(hf x).deriv,sub_zero] at h
  have hu := hx.1
  have hw := hx.2
  rw [he] at hd
  have h₁ : (j x).re ≤ -2*v*t*f 0 := by
    rw [h,div_le_iff₀ ht]; linarith only [hd]
  have h₂ := linear_error (z:=x) hj hp hb (by
    rw [Complex.norm_real,Real.norm_of_nonneg hu.le]; exact hw.trans hr)
  have h₃ := (Complex.abs_re_le_norm _).trans h₂
  rw [Complex.sub_re,Complex.sub_re,h₀,sub_zero,Complex.re_ofReal_mul,
    Complex.norm_real,Real.norm_of_nonneg hu.le] at h₃
  have h₄ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hw.le
    (by positivity : 0 ≤ 12*C^3)).trans hs) (mul_pos hz hu).le
  apply le_of_mul_le_mul_left _ hu
  linarith only [h₁,(abs_le.mp h₃).1,h₄,mul_le_mul_of_nonneg_left hw.le (mul_pos hv hz).le]

end Exciton.Weak
