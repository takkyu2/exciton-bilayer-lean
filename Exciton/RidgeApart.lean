module

public import Exciton.RidgeCost

/-! Localize translated inputs using only a dual norm and one pointwise product estimate. -/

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

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}


theorem weight_bound (hh : 0 ≤ α) (hb : 0 ≤ β)
    (h : ∀ x, α * |u x| ≤ β * |v x|) (p : Wind N) :
    α * ‖weight u p‖ ≤ β * ‖weight v p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,norm_weight,norm_weight,mul_sum,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_assoc,← mul_assoc]
  have he := pow_le_pow_left₀ (mul_nonneg hh (abs_nonneg _)) (h x) 2
  rw [mul_pow,mul_pow,sq_abs,sq_abs] at he
  exact mul_le_mul_of_nonneg_right he (size_nn ..)

theorem cross_small (hx : Coat n x u) (hy : Coat n y v)
    (hf : Band x F) (hg : Band y G) (p : Wind N) :
    4 * ‖weight (focus v G n) p‖ ≤ rate n y x * ‖weight (escape u F n) p‖ := by
  apply weight_bound (by norm_num) (exp_pos _).le
  intro z
  have h₁ := focus_pos hx.pos F n z
  have h₂ := focus_pos hy.pos G n z
  rw [abs_of_pos h₂,escape,abs_of_pos (inv_pos.mpr h₁),← div_eq_mul_inv,le_div_iff₀ h₁,mul_assoc]
  exact rate_cross hy hx hg hf z

omit [Fintype I] [DecidableEq I] in
theorem seed (he : α ≤ 1) (hs : ∀ i, Coat n (c i) (u₀ i)) (hb : ∀ i, Band (c i) (F₀ i))
    (hh : ∀ i a b, ‖weight (escape (u₀ i) (F₀ i) n) (V i a - V i b)‖ ≤ α)
    (M : I → I → ℝ) (hm : ∀ i j, i ≠ j → M j i = rate n (c j) (c i)) :
    Apart (fun i => weight (focus (u₀ i) (F₀ i) n)) V α M := by
  intro i j h a b
  rw [hm _ _ h]
  have hx := cross_small (hs i) (hs j) (hb i) (hb j) (V i a - V i b)
  have ht : 0 ≤ rate n (c j) (c i) := (exp_pos _).le
  refine le_trans ?_ (hx.trans (mul_le_of_le_one_right ht ((hh i a b).trans he)))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) he) (norm_nonneg _)

end Exciton.Boreas
