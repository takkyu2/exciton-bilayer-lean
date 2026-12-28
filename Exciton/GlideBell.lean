module

public import Exciton.GlideCenter

/-! Gaussian approximation on the shifted vertical contour, with a wider summable envelope. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem exp_perturb (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ 2*‖z‖ * Real.exp ‖z‖ := by
  have hh := Real.one_le_exp (norm_nonneg z)
  rcases le_total ‖z‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_le h).trans (le_mul_of_one_le_right (by positivity) hh)
  refine (norm_sub_le ..).trans ?_
  rw [Complex.norm_exp,norm_one]
  have ht := Real.exp_le_exp.mpr (Complex.re_le_norm z)
  nlinarith

def bell (M y : ℝ) := Real.exp (-(M*y^2/4))

theorem small_perturb (ht : 0 ≤ a) (hδ : 0 < δ) (hs : δ ≤ 1/1000000)
    (hz : ‖z‖ ≤ 32*δ*a) :
    Real.exp (-(a/4)) * ‖Complex.exp z - 1‖ ≤ 1024*δ*Real.exp (-(a/16)) := by
  refine (mul_le_mul_of_nonneg_left (exp_perturb z) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add]
  have he : 2*‖z‖ ≤ 1024*δ*Real.exp (a/16) := by
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a/16)) hδ.le
    linarith
  have hn : -(a/4) + ‖z‖ ≤ -(a/8) := by nlinarith
  refine (mul_le_mul he (Real.exp_le_exp.mpr hn) (Real.exp_pos _).le (by positivity)).trans ?_
  rw [mul_assoc,← Real.exp_add]
  exact le_of_eq (by ring_nf)

theorem bell_pos (M y : ℝ) : 0 < bell M y := Real.exp_pos _

theorem bell_flat (hM : 0 < M) (y : ℝ) : bell M y ≤ bell (M/4) y := by
  apply Real.exp_le_exp.mpr
  nlinarith [show 0 ≤ M*y^2 by positivity]

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem inner (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) (hy : |y| ≤ 1) :
    ‖f (x+y*Complex.I) / f x - bell M y‖ ≤ 1024*δ*bell (M/4) y := by
  obtain ⟨L,h₁,h₂⟩ := hf.centered_log hx ha
  have hn : ‖(y:ℂ)*Complex.I‖ = |y| := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hs := h₁ _ (hn.le.trans hy)
  rw [hn,sq_abs, mul_assoc (32*δ)] at hs
  have hm := hf.positive
  have he : (M:ℂ)*(y*Complex.I)^2/4 = ((-(M*y^2/4):ℝ):ℂ) := by
    rw [mul_pow,Complex.I_sq]
    push_cast
    ring
  rw [h₂ _ (hn.le.trans hy),he,Complex.exp_add,← Complex.ofReal_exp,← show bell M y =
    Real.exp (-(M*y^2/4)) from rfl,← mul_sub_one,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (bell_pos ..).le]
  have ht := small_perturb (by positivity : 0 ≤ M*y^2) hf.accuracy hf.small hs
  unfold bell
  rwa [show M/4*y^2/4 = M*y^2/16 by ring]

end Shape

end Glide

end Exciton
