module

public import Exciton.ArcTogether

/-! Real logarithms on the central disk and the quadratic cost of leaving the saddle. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def height (f : ℂ → ℂ) (z : ℂ) := Real.log ‖f z‖

def level (M : ℝ) (f : ℂ → ℂ) (z : ℂ) := height f z - height (gauss M) z

namespace Shape

variable (hf : Shape f M δ R)
include hf

theorem level_le (hz : ‖z‖ ≤ 2) : |level M f z| ≤ δ*M := by
  have he : level M f z = Real.log ‖f z / gauss M z‖ := by
    rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (hf.nonzero hz))
      (norm_ne_zero_iff.mpr (show gauss M z ≠ 0 from Complex.exp_ne_zero _))]
    rfl
  rw [he,abs_le]
  have hh := hf.estimate z hz
  have hp := (Real.exp_pos _).trans_le hh.1
  exact ⟨(Real.le_log_iff_exp_le hp).mpr hh.1,(Real.log_le_iff_le_exp hp).mpr hh.2⟩

def center := Classical.choose hf.saddle

theorem central : |hf.center| ≤ 1/4 := (Classical.choose_spec hf.saddle).1.le

theorem derivative_zero : HasDerivAt f 0 (hf.center:ℂ) :=
  (Classical.choose_spec hf.saddle).2

theorem rise (hx : |x| ≤ 1/4) :
    height f hf.center + M*(x-hf.center)^2/8 ≤ height f x := by
  obtain ⟨L,hL,he⟩ := hf.centered_log hf.central hf.derivative_zero
  let z : ℂ := ↑(x-hf.center)
  have hez : ‖z‖ = |x-hf.center| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hz : ‖z‖ ≤ 1 := by rw [hez]; linarith [abs_sub x hf.center,hf.central]
  have hh := he z hz
  rw [show (hf.center:ℂ)+z = x by simp [z]] at hh
  have hh' := congrArg (fun v => Real.log ‖v‖) hh
  have ha : (M:ℂ)*z^2/4 = Complex.ofReal (M*(x-hf.center)^2/4) := by simp [z]
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr (hf.real_ne hx))
    (norm_ne_zero_iff.mpr (hf.real_ne hf.central)),Complex.norm_exp,Real.log_exp,
    Complex.add_re,ha,Complex.ofReal_re] at hh'
  have hl := (Complex.abs_re_le_norm _).trans (hL z hz)
  rw [hez,sq_abs] at hl
  have hc := mul_le_mul_of_nonneg_right hf.small
    (mul_nonneg hf.positive.le (sq_nonneg (x-hf.center)))
  unfold height
  linarith [(abs_le.mp hl).1,mul_nonneg hf.positive.le (sq_nonneg (x-hf.center))]

end Shape

end Glide

end Exciton
