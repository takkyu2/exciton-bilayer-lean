module

public import Exciton.VortConvol

/-! Recover a smooth approximation depending only on the physical edge field, with all periods unchanged. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Glaze
variable {y₀ : Point N → ι → ℝ} {u : Lines N × Coloring N (Tones Q)}

variable {W : (Point N → ι → ℝ) → ℝ} {c : ι → ℝ}

open MeasureTheory Topology Filter
variable {b : ContDiffBump (0 : Wind N)} {β γ ε : ℝ} {U : (Point N → ι → ℝ) → ℝ}

def readFee (W : (Point N → ι → ℝ) → ℝ) (p : Wind N) := W (physical p)

def blurFee (b : ContDiffBump (0 : Wind N)) (W : (Point N → ι → ℝ) → ℝ)
    (y : Point N → ι → ℝ) := blur b (readFee W) (overlay y)

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem physical_overlay (y : Point N → ι → ℝ) : physical (overlay y) = y := by
  funext x i; simp [physical,first,other,mainCol,overlay]

theorem overlay_continuous (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Continuous (overlay (N:=N)) := by
  let L : (Point N → ι → ℝ) →ₗ[ℝ] Wind N := {
    toFun := overlay
    map_add' := by
      intro y z
      apply wind_ext; rintro (i|i) x <;> simp [overlay]
    map_smul' := by
      intro c y
      apply wind_ext; rintro (i|i) x <;> simp [overlay] }
  exact L.continuous_of_finiteDimensional

theorem read_cont (hf : Continuous (readFee W)) : Continuous W := by
  have he : W = readFee W ∘ overlay := by funext y; simp [readFee,physical_overlay]
  rw [he]
  exact hf.comp (overlay_continuous _)

theorem blur_read (b : ContDiffBump (0 : Wind N)) (W : (Point N → ι → ℝ) → ℝ) :
    readFee (blurFee b W) = blur b (readFee W) := by
  funext p
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change _ * W (physical (overlay (physical p)-t)) = _ * W (physical (p-t))
  have he : physical (overlay (physical p)-t) = physical (p-t) := by
    funext x i; rw [physical_sub,physical_overlay,physical_sub]
  rw [he]

theorem blur_periods (b : ContDiffBump (0 : Wind N)) (h : repeats Q W) :
    repeats Q (blurFee b W) := by
  intro y z
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change _ * W (physical (overlay (translateField Q y z)-t)) = _ * W (physical (overlay y-t))
  have he : physical (overlay (translateField Q y z)-t) =
      translateField Q (physical (overlay y-t)) z := by
    funext x i
    rw [physical_sub,physical_overlay]
    simp only [translateField,physical_sub,physical_overlay]
    ring
  rw [he,h]

theorem blur_difference (hc : ∀ p, |blur b (readFee W) p - readFee W p| ≤ ε)
    (y : Point N → ι → ℝ) : |blurFee b W y - W y| ≤ ε := by
  simpa only [readFee,physical_overlay,blurFee] using hc (overlay y)

end Exciton.Boreas.Vortex
