module

public import Exciton.Nacre

/-! Gaining one square root of the cell count for a centered insertion. -/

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

theorem norm_center (hg : Close f g M δ R) (hx : |x| ≤ 1/4) :
    ‖g x/f x‖ ≤ 2 := by
  have hh := norm_le_norm_sub_add (g x/f x) 1
  rw [norm_one] at hh
  linarith [hg.center x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith),hf.small]

theorem inner_norm (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) (hy : |y| ≤ 1) :
    ‖f (x+y*Complex.I) / f x‖ ≤ 2*bell (M/4) y := by
  have ht := norm_sub_norm_le (f (x+y*Complex.I)/f x) (bell M y:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg (bell_pos ..).le] at ht
  have hu := ht.trans (hf.inner hx ha hy)
  nlinarith [hf.small,bell_pos (M/4) y,bell_flat hf.positive y]

omit hf in
theorem bell_grad (hM : 0 < M) (y : ℝ) :
    |y| * bell (M/4) y ≤ 8 / Real.sqrt M * bell (M/4/4) y := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_right_comm,mul_comm (8:ℝ)]
  rw [bell,bell,show -(M/4/4*y^2/4) = -(M/4*y^2/4) + 3*M*y^2/64 by ring,
    Real.exp_add,mul_assoc,mul_comm |y|,mul_comm (_*_)]
  have hh : Real.sqrt M * |y| ≤ Real.exp (3*M*y^2/64)*8 := by
    have hi := sq_nonneg (Real.sqrt M * |y| - 4)
    rw [sub_sq,mul_pow,Real.sq_sqrt hM.le,sq_abs] at hi
    linarith [Real.add_one_le_exp (3*M*y^2/64),mul_nonneg hM.le (sq_nonneg y)]
  convert mul_le_mul_of_nonneg_left hh (Real.exp_pos (-(M/4*y^2/4))).le using 1 <;> ring

theorem first_small (hg : Close f g M δ R) (hc : Differentiable ℂ g)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) (hy : |y| ≤ 1) :
    ‖(g (x+y*Complex.I) - g x/f x*f (x+y*Complex.I)) / f x‖ ≤
      (32*δ/Real.sqrt M) * bell (M/4/4) y := by
  let z := (x:ℂ)+y*Complex.I
  have hz : ‖(y:ℂ)*Complex.I‖ ≤ 1 := (imag_size y).le.trans hy
  have hne := hf.nonzero (disk_shift hx hz)
  have he : (g z-g x/f x*f z)/f x =
      (g z/f z-g x/f x)*(f z/f x) := by
    rw [sub_mul,div_mul_div_cancel₀ hne,sub_div,mul_div_assoc]
  have ht := hf.ratio_lip hg hc hx hz
  rw [imag_size] at ht
  change ‖(g z-g x/f x*f z)/f x‖ ≤ _
  rw [he,norm_mul]
  have hd := hf.accuracy
  exact (mul_le_mul ht (hf.inner_norm hx ha hy) (norm_nonneg _) (by positivity)).trans
    (by convert mul_le_mul_of_nonneg_left (bell_grad hf.positive y)
          (show 0 ≤ 4*δ by positivity) using 1 <;> ring)

end Shape


end Glide

end Exciton
