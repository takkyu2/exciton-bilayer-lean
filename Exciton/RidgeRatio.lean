module

public import Exciton.RidgeCross

/-! Both reciprocal weights vary slowly relative to the separation at a previous scale. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}


def Slow (m : ℕ) (x : Point N) (u : Point N → ℝ) :=
  ∀ y, u x ≤ exp (20 + rangeD m x y/8) * u y ∧ u y ≤ exp (20 + rangeD m x y/8) * u x

theorem Band.ratio (h : Band o F) (hc : Coat n o u) (hm : m < n)
    (he : gap m ≤ distance o x ∨ gap m ≤ distance o y ∨ m = 0) :
    focus u F n x ≤ exp (20+rangeD m x y/8) * focus u F n y := by
  have hx := hc.pos x
  have hy := hc.pos y
  have hf := focus_pos hc.pos F n y
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,h.product hc,h.product hc]
  have hb := bonus_nn F n y
  refine le_trans (mul_le_mul (pow_le_pow_left₀ hx.le (hc.ratio hm x y) 2)
    (h.compare he n) (by have := bonus_nn F n x; positivity) (by positivity)) ?_
  rw [mul_pow,mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [sq,← exp_add,← exp_add,sq,← exp_add,exp_le_exp]
  linarith only [range_nn m x y]

theorem Band.slow (h : Band o F) (hc : Coat n o u) (hm : m < n)
    (he : gap m ≤ distance o x ∨ m = 0) : Slow m x (focus u F n) := by
  intro y
  constructor
  · exact h.ratio hc hm (by tauto)
  rw [range_rev]
  exact h.ratio hc hm (by tauto)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Slow.inv (h : Slow m x u) (hu : ∀ y, 0 < u y) : Slow m x (fun y => (u y)⁻¹) := by
  intro y
  have hx := hu x
  have hy := hu y
  constructor
  · rw [← div_eq_mul_inv,le_div_iff₀ hy,inv_mul_le_iff₀ hx,mul_comm]
    exact (h y).2
  rw [← div_eq_mul_inv,le_div_iff₀ hx,inv_mul_le_iff₀ hy,mul_comm]
  exact (h y).1

end Exciton.Boreas
