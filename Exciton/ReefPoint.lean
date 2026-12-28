module

public import Exciton.ReefDisk

/-! Loss of one Gaussian moment in the change of a normalized vertical profile. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem relative_change (hz : ‖z‖ ≤ a) (hw : ‖w‖ ≤ a) {d : ℂ}
    (he : w = Complex.exp d * z) : ‖w-z‖ ≤ 2*‖d‖*a := by
  have ha := (norm_nonneg _).trans hz
  rcases le_total ‖d‖ 1 with hd|hd
  · rw [he,← sub_one_mul,norm_mul]
    exact mul_le_mul (Complex.norm_exp_sub_one_le hd) hz (norm_nonneg _) (by positivity)
  exact (norm_sub_le ..).trans (by linarith only [hw,hz,mul_le_mul_of_nonneg_right hd ha])

theorem compare_vertical (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hr : Reflected f) (hs : Reflected g) (hx : |x| ≤ 1/4) (hc : 0 < c)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → |height g z - height f z| ≤ c)
    (hy : |y| ≤ 1) :
    ‖g (x+y*Complex.I)/g x - f (x+y*Complex.I)/f x‖ ≤
      128*c/Real.sqrt M * bell (M/4/4) y := by
  obtain ⟨l,hl,he⟩ := disk_compare hf hg hx hc hb ((Shape.imag_size y).le.trans hy)
  rw [Shape.imag_size] at hl
  exact (relative_change (hf.vertical hr hx hy) (hg.vertical hs hx hy) he).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
      (bell_pos ..).le).trans (by
        convert mul_le_mul_of_nonneg_left (Shape.bell_grad hf.positive y)
          (show 0 ≤ 16*c by positivity) using 1 <;> ring))

end Exciton.Glide
