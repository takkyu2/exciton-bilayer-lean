module

public import Exciton.FloeEven
public import Exciton.CrestBase

/-! Control the variation of the nonconstant layers uniformly at arbitrary fixed bonds. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {K₀ : Edge N → Edge N → ℝ} {D β γ : ℝ} {f₀ : ℂ → ℂ}

structure Centered (G : ℂ → (Point N → ℝ) → ℝ) (c : ℝ) : Prop extends Layers G c where
  even : ∀ x : ℝ, |x| ≤ 1/4 → ∀ t, G x (-t) = G x t
  periodic : ∀ x : ℝ, |x| ≤ 1/4 → Knots.Cycle (G x)
  shift : ∀ x : ℝ, |x| ≤ 1/4 → ∀ A e, spread G x (A+Pi.single e (2*π)) = spread G x A
  base : ContinuousOn (fun x : ℝ => G x 0) Knots.zone
  close : ∀ x : ℝ, |x| ≤ 1/4 → |G x 0 - sizeR N*x^2/4| ≤ c*sizeR N
  curve : ∀ x t : ℝ, |x| ≤ 1/4 → |t| ≤ 1 →
    |G (↑(x+t)) 0 + G (↑(x-t)) 0 - 2*G x 0 - sizeR N*t^2/2| ≤ 64*c*sizeR N*t^2

theorem center_shape (hf : Glide.Shape f₀ (sizeR N) γ β) (hc : γ ≤ c)
    (he : ∀ x : ℝ, Glide.height f₀ x = G x 0) :
    ContinuousOn (fun x : ℝ => G x 0) Knots.zone ∧
    (∀ x : ℝ, |x| ≤ 1/4 → |G x 0 - sizeR N*x^2/4| ≤ c*sizeR N) ∧
    (∀ x t : ℝ, |x| ≤ 1/4 → |t| ≤ 1 →
      |G (↑(x+t)) 0 + G (↑(x-t)) 0 - 2*G x 0 - sizeR N*t^2/2| ≤ 64*c*sizeR N*t^2) := by
  have hb (z : ℂ) (hz : ‖z‖ ≤ 2) : |Glide.level (sizeR N) f₀ z| ≤ c*sizeR N :=
    (hf.level_le hz).trans (mul_le_mul_of_nonneg_right hc hf.positive.le)
  refine ⟨by simp_rw [← he]; exact hf.central_cont,fun x hx => ?_,fun x t hx ht => ?_⟩
  · have hu := hb x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
    rwa [Glide.level,he,Glide.Shape.height_gauss] at hu
  have hh := hf.level_disk.curve hb (mul_pos (hf.accuracy.trans_le hc) hf.positive) hx ht
  simp only [Glide.level,he,Glide.Shape.height_gauss] at hh
  rw [abs_le]; constructor <;> linarith only [abs_le.mp hh]

theorem Layers.change (h : Layers G c) (hx : |ξ| ≤ 1/4) (hy : |η| ≤ 1/4) (A : Edge N → ℝ) :
    |(spread G ξ A - spread G η A) - (G ξ 0 - G η 0)| ≤ sizeR N * |ξ-η| := by
  have hc := h.pos
  have hb (i : Point N) (k : ℕ) :
      |portion G ξ i k A - portion G η i k A| ≤ 8*c*|ξ-η| * (1/16:ℝ)^k :=
    ((h.round i k).lip hy hx (Trails.chart i k A)).trans_eq (by ring)
  simp only [spread,add_sub_add_comm (G ξ 0),add_sub_cancel_left,← sum_sub_distrib]
  refine (sum_control N _ _ (by positivity) hb).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right h.small (abs_nonneg (ξ-η)),abs_nonneg (ξ-η)]

end Exciton.Boreas.Vortex
