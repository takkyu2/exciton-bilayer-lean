module

public import Exciton.VortBlur

/-! Mollification preserves the rectangle constants and simultaneous reversal. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze Filter Topology
variable {φ ψ : Wind N → ℝ} {α β γ : ℝ} {w : Point N → ℝ}

open MeasureTheory
variable {b : ContDiffBump (0 : Wind N)}

theorem blur_even (b : ContDiffBump (0 : Wind N)) (he : ∀ p, φ (-p) = φ p) (x : Wind N) :
    blur b φ (-x) = blur b φ x := by
  let := wind_neg_inv N
  rw [blur,blur,← integral_neg_eq_self (fun t => b.normed MeasureTheory.volume t * φ (-x-t))]
  exact integral_congr_ae (Eventually.of_forall fun t => by
    simp only [b.normed_neg,show -x- -t= -(x-t) by abel,he])

theorem blur_corner (b : ContDiffBump (0 : Wind N)) (hf : Continuous φ) (x a c : Wind N) :
    corner (blur b φ) x a c =
      ∫ t, b.normed MeasureTheory.volume t * corner φ (x-t) a c := by
  rw [corner,blur,blur,blur,blur,← integral_sub (blur_int b hf _) (blur_int b hf _),
    ← integral_sub (blur_int b hf _) (blur_int b hf _),
    ← integral_sub]
  rotate_left
  · exact (blur_int b hf (x+a+c)).sub (blur_int b hf (x+a))
  · exact (blur_int b hf (x+c)).sub (blur_int b hf x)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [corner,sub_add_eq_add_sub,mul_sub]

theorem Rectangles.blur (h : Rectangles φ α) (hf : Continuous φ)
    (b : ContDiffBump (0 : Wind N)) : Rectangles (Vortex.blur b φ) α := by
  intro w hw x a c s t
  rw [blur_corner b hf,← Real.norm_eq_abs]
  let D := |t| * (|s| * (α * chargeNorm w a c))
  let f := fun z : Wind N => b.normed MeasureTheory.volume z * corner φ (x-z) (s • a) (t • c)
  have hi : Integrable f := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold f corner
      have hc := b.continuous_normed (μ:=MeasureTheory.volume)
      fun_prop
    exact b.hasCompactSupport_normed.mul_right
  calc
    _ ≤ ∫ z, ‖f z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, b.normed MeasureTheory.volume z * D := by
      apply integral_mono hi.norm (b.integrable_normed.mul_const D)
      intro z
      have hn := b.nonneg_normed (μ:=MeasureTheory.volume) z
      unfold f
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (h w hw _ _ _ _ _) hn
    _ = _ := by rw [integral_mul_const,b.integral_normed,one_mul]

end Exciton.Boreas.Vortex
