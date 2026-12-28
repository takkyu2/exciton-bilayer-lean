module

public import Exciton.TwinGain

/-! Dual weight on directions supported in enlarged neighborhoods. -/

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

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem twin_inverse (hz : n ≤ m+3 ∨ z ∈ both F G (m+2)) :
    ((twinWeight F G n)⁻¹ z)^2 ≤ (8*gain m n)^2 := by
  rw [Pi.inv_apply,inv_pow,inv_le_iff_one_le_mul₀ (by
    have := twin_pos F G n z; positivity),mul_pow,gain_sq,twinWeight,focus_sq,one_pow]
  have h : (2:ℝ)^n ≤ 2^(m+3) * (bonus (both F G) n z+1) := by
    by_cases hn : n ≤ m+3
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (bonus_nn ..)))
    have hb := bonus_min (show m+2 < n by omega) (hz.resolve_left hn)
    have hh := mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_right zero_le_one))
      (show 0 ≤ (2:ℝ)^(m+3) by positivity)
    rwa [← pow_add,Nat.add_sub_of_le (by omega)] at hh
  rw [pow_add] at h
  have hh := bonus_nn (both F G) n z
  field_simp
  linarith only [h,show (0:ℝ) ≤ 2^n by positivity]

theorem twin_lower (hp : n ≤ m+3 ∨ trim (both F G (m+2)) p = p) :
    ‖weight ((twinWeight F G n)⁻¹) p‖ ≤ 8*gain m n*‖p‖ := by
  have := gain_pos m n
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_weight,mul_pow,← size_sum,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : n ≤ m+3 ∨ z ∈ both F G (m+2)
  · exact mul_le_mul_of_nonneg_right (twin_inverse hz) (size_nn ..)
  push Not at hz
  have he := hp.resolve_left hz.1.not_ge
  have hn : sizeAt p z = 0 := by
    rw [← he]
    simp [sizeAt,col_trim,hz.2]
  rw [hn,mul_zero,mul_zero]

theorem twin_dual (hp : n ≤ m+3 ∨ trim (both F G (m+2)) p = p) (q : Wind N) :
    |dot p q| ≤ 8*gain m n*‖weight (twinWeight F G n) q‖*‖p‖ := by
  have he (x) : ((twinWeight F G n)⁻¹) x * twinWeight F G n x = 1 :=
    inv_mul_cancel₀ (twin_pos _ _ _ _).ne'
  rw [← weight_dual he p q,mul_right_comm (8*gain m n)]
  exact (dot_abs ..).trans (mul_le_mul_of_nonneg_right (twin_lower hp) (norm_nonneg _))

end Exciton.Boreas
