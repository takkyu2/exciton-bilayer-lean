module

public import Exciton.VortLocal
public import Exciton.SpireWalk

/-! Uniform continuity for bounded potentials and smooth local averages preserving increments. -/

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

theorem Rectangles.quadratic (h : Rectangles φ α) (x v : Wind N) :
    |φ (x+v)+φ (x-v)-2*φ x| ≤ α * ‖v‖^2 := by
  have he := h 1 (testing_one N) (x-v) v v 1 1
  simp only [corner,one_smul,sub_add_cancel,abs_one,one_mul,chargeNorm,inv_one,weight_one,
    add_self_div_two] at he
  convert he using 2
  ring

theorem Rectangles.uniform (h : Rectangles φ α) (ha : 0 ≤ α)
    (hb : ∀ p, |φ p| ≤ β) : UniformContinuous φ := by
  have hβ := (abs_nonneg _).trans (hb 0)
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨min 1 (ε/(2*β+2*α+1)),by positivity,?_⟩
  intro x y hxy
  rw [lt_min_iff,dist_eq_norm] at hxy
  rw [Real.dist_eq]
  by_cases he : x = y
  · simpa [he] using hε
  have hp := norm_sub_pos_iff.mpr he
  have hh := Glide.increment_scaled hp.le hxy.1.le hβ
    (by positivity : 0 ≤ α*‖x-y‖^2) hb (fun t => h.quadratic t (x-y)) y
  rw [add_sub_cancel] at hh
  have ht := (lt_div_iff₀ (by positivity : 0 < 2*β+2*α+1)).mp hxy.2
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh,mul_lt_mul_of_pos_left ht hp,sq_nonneg ‖x-y‖]

def blur (b : ContDiffBump (0 : Wind N)) (φ : Wind N → ℝ) (p : Wind N) :=
  ∫ t, b.normed MeasureTheory.volume t * φ (p-t)

theorem blur_conv (b : ContDiffBump (0 : Wind N)) (φ : Wind N → ℝ) :
    blur b φ = convolution (b.normed MeasureTheory.volume) φ (ContinuousLinearMap.lsmul ℝ ℝ)
      MeasureTheory.volume := rfl

theorem wind_neg_inv (N : ι → ℕ) [∀ i, NeZero (N i)] :
    (MeasureTheory.volume : Measure (Wind N)).IsNegInvariant := by
  let := FiniteDimensional.proper ℝ (Wind N)
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular _

theorem blur_smooth (b : ContDiffBump (0 : Wind N)) (hf : Continuous φ) :
    ContDiff ℝ 2 (blur b φ) := by
  let := wind_neg_inv N
  rw [blur_conv]
  exact (b.hasCompactSupport_normed (μ:=MeasureTheory.volume)).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (n:=2) b.contDiff_normed hf.locallyIntegrable

theorem blur_int (b : ContDiffBump (0 : Wind N)) (hf : Continuous φ) (p : Wind N) :
    Integrable fun t => b.normed MeasureTheory.volume t * φ (p-t) :=
  (b.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.mul_right

theorem blur_close (hf : UniformContinuous φ) (hε : 0 < γ) :
    ∃ b, ∀ p, |blur b φ p - φ p| ≤ γ := by
  obtain ⟨δ,hδ,he⟩ := Metric.uniformContinuous_iff.mp hf γ hε
  let b : ContDiffBump (0 : Wind N) := ⟨δ/2,δ,by positivity,by linarith⟩
  refine ⟨b,fun p => ?_⟩
  rw [blur_conv,← Real.dist_eq]
  exact ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
    (fun _ hx => (he hx).le)

end Exciton.Boreas.Vortex
