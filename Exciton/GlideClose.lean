module

public import Exciton.GlideBell

/-! Two sectors of the contour. The perturbed numerator can carry complex observables. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

structure Close (f g : ℂ → ℂ) (M δ R : ℝ) : Prop where
  center : ∀ z, ‖z‖ ≤ 2 → ‖g z / f z - 1‖ ≤ δ
  far : ∀ z : ℂ, |z.re| ≤ 1/4 → 1 ≤ |z.im| → |z.im| ≤ Real.pi * R →
    ‖g z‖ ≤ Real.exp (-M/10)

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem self : Close f f M δ R :=
  ⟨fun z hz => by simpa [hf.nonzero hz] using hf.accuracy.le,hf.tail⟩

theorem main_part (hg : Close f g M δ R)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) (hy : |y| ≤ 1) :
    ‖g (x+y*Complex.I) / f x - bell M y‖ ≤ 1026*δ*bell (M/4) y := by
  let z := (x:ℂ)+y*Complex.I
  have hz : ‖z‖ ≤ 2 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith
  have hb := hf.inner hx ha hy
  have he : ‖f z / f x‖ ≤ 2*bell (M/4) y := by
    have ht := norm_sub_norm_le (f z/f x) (bell M y:ℂ)
    rw [Complex.norm_real,Real.norm_of_nonneg (bell_pos ..).le] at ht
    have hu := ht.trans hb
    nlinarith [hf.small,bell_pos (M/4) y,bell_flat hf.positive y]
  have heq : g z / f x - bell M y =
      (g z / f z - 1)*(f z / f x) + (f z/f x - bell M y) := by
    rw [sub_mul,one_mul,div_mul_div_cancel₀ (hf.nonzero hz)]
    ring
  have hδ := hf.accuracy
  rw [show (x:ℂ)+y*Complex.I = z from rfl,heq]
  exact (norm_add_le ..).trans (by rw [norm_mul]; exact
    (add_le_add (mul_le_mul (hg.center z hz) he (norm_nonneg _) hδ.le) hb).trans (by linarith))

theorem other_part (hg : Close f g M δ R)
    (hx : |x| ≤ 1/4) (hy : 1 ≤ |y|) (hy' : |y| ≤ Real.pi * R) :
    ‖g (x+y*Complex.I) / f x - bell M y‖ ≤ 2 * Real.exp (-M/12) := by
  have ht : ‖g (x+y*Complex.I)‖ ≤ Real.exp (-M/10) :=
    hg.far _ (by simpa using hx) (by simpa using hy) (by simpa using hy')
  have hp := hf.positive
  have h₁ : ‖g (x+y*Complex.I) / f x‖ ≤ Real.exp (-M/12) := by
    rw [norm_div]
    refine (div_le_div_of_nonneg_right ht (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (hf.floor_simple hx)).trans ?_)
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hf.small]
  have h₂ : bell M y ≤ Real.exp (-M/12) := by
    apply Real.exp_le_exp.mpr
    have hsq : 1 ≤ y^2 := by nlinarith [sq_abs y]
    nlinarith
  refine (norm_sub_le ..).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (bell_pos ..).le]
  linarith

end Shape

end Glide

end Exciton
