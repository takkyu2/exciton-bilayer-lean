module

public import Exciton.Vault

/-! The optimal real source moves by at most the inverse volume times a one-coordinate step. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {K : I → I → ℝ}
    {F : ℝ → (I → ℝ) → ℝ} {M D : ℝ} {x y u v : ℝ} {A : I → ℝ} {i j : I}

namespace Basin
variable (h : Basin F K M D)
include h

theorem move (A : I → ℝ) (i : I) (u : ℝ) :
    |h.site (A+Pi.single i u) - h.site A| ≤ 8*D/M*|u| := by
  let B := A+Pi.single i u
  let x := h.site A
  let y := h.site B
  have hp := h.pos
  have hn := h.nonneg
  by_cases he : y = x
  · change |y-x| ≤ _
    rw [he,sub_self,abs_zero]
    positivity
  have h₁ : M/16*(y-x)^2 ≤ F y A - F x A := h.gap A (h.small B)
  have h₂ : M/16*(x-y)^2 ≤ F x B - F y B := h.gap B (h.small A)
  have h₃ : |(F y B-F y A) - (F x B-F x A)| ≤ D*|u| * |y-x| :=
    h.mixed x y (h.small A) (h.small B) A i u
  have h₄ := (abs_le.mp h₃).1
  change |y-x| ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine le_of_mul_le_mul_right ?_ (abs_pos.mpr (sub_ne_zero.mpr he))
  rw [mul_right_comm _ M,← sq,sq_abs]
  linarith

theorem upper (A : I → ℝ) (i : I) (u : ℝ) :
    diff h.low A (Pi.single i u) ≤ diff (F (h.site A)) A (Pi.single i u) :=
  sub_le_sub (h.below _ (h.small A)) (le_refl _)

theorem lower (A : I → ℝ) (i : I) (u : ℝ) :
    diff (F (h.site (A+Pi.single i u))) A (Pi.single i u) ≤ diff h.low A (Pi.single i u) :=
  sub_le_sub (le_refl _) (h.below A (h.small _))

end Basin

end Knots

end Exciton
