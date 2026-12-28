module

public import Exciton.VortPeriodBlur
public import Exciton.VortLimit

/-! Compact cosine stiffness from bounded, even, periodic increments without differentiating the perturbation. -/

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

theorem Tuning.rough_fall (h : Tuning Q A D R Λ)
    (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hb : broad N) (hw : regular N) (hr : repeats Q W)
    (hα : 0 ≤ α) (hβ : 0 < β) (hh : ∀ i, 8/(Q i).depth ≤ β)
    (hφ : Rectangles (readFee W) α) (he : 65*β+α ≤ 1/64)
    (hv : ∀ p, |readFee W p| ≤ γ) (hev : ∀ p, readFee W (-p) = readFee W p)
    (hn : (Fintype.card (Point N):ℝ) * (∑ i, (c i)^2) ≤ (1/4:ℝ)^2) :
    angleMass Q W c + angleMass Q W (-c) ≤
      (2-(Fintype.card (Point N):ℝ) * (∑ i, (c i)^2)/8) * angleMass Q W 0 := by
  have hu := hφ.uniform hα hv
  refine mass_pass (by linarith only [hn]) (read_cont hu.continuous) fun ε hε => ?_
  obtain ⟨b,hcl⟩ := blur_close hu hε
  have hs : ContDiff ℝ 2 (readFee (blurFee b W)) := by
    rw [blur_read]; exact blur_smooth b hu.continuous
  have h₀ := read_cont hs.continuous
  have h₁ : Rectangles (readFee (blurFee b W)) α := by
    rw [blur_read]; exact hφ.blur hu.continuous b
  have h₂ := (fee_rectangles hβ.le hh).add h₁
  have h₃ := h₂.mild ((fee_smooth Q).add hs) (by positivity)
  refine ⟨blurFee b W,h₀,blur_difference hcl,
    h.cosine_fall hd ha hc hb hw (blur_periods b hr) h₀ h₃ he ?_ hn⟩
  intro p
  change feeOnWind Q (-p) + readFee (blurFee b W) (-p) = feeOnWind Q p + readFee (blurFee b W) p
  rw [fee_even,blur_read,blur_even b hev]

end Exciton.Boreas.Vortex
