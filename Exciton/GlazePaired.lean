module

public import Exciton.GlazeSlack

/-! Transfer a bound through a pair when the mean matches and the variance contracts. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

variable {p q a b : E}

theorem sq_pair (huv : u+v=1) (x y : E) :
    ‖u • x+v • y‖^2 + u*v*‖x-y‖^2 = u*‖x‖^2+v*‖y‖^2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linear_combination (u*‖x‖^2+v*‖y‖^2)*huv

theorem paired_transfer (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (hp : ‖W p‖^2 ≤ d^2*(‖W a‖^2+c^2)) (hq : ‖W q‖^2 ≤ d^2*(‖W b‖^2+c^2))
    (hc : d^2*‖W (a-b)‖^2 ≤ ‖W (p-q)‖^2) :
    ‖W (u • p+v • q)‖^2 ≤ d^2*(‖W (u • a+v • b)‖^2+c^2) := by
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  rw [map_sub,map_sub] at hc
  linarith only [sq_pair huv (W p) (W q),congrArg (d^2 * ·) (sq_pair huv (W a) (W b)),
    congrArg (· * (d^2*c^2)) huv,mul_le_mul_of_nonneg_left hp hu,
    mul_le_mul_of_nonneg_left hq hv,mul_le_mul_of_nonneg_left hc (mul_nonneg hu hv)]

theorem split_transfer (hd : 0 ≤ d) (h₀ : Fits W (B+C) (2*d)) (h₁ : Fits W C (4*d))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v=1)
    (hp : ‖W p‖^2 ≤ d^2*(‖W (y-a+(B+C) p-z)‖^2+c^2))
    (hq : ‖W q‖^2 ≤ d^2*(‖W (y-b+(B+C) q-z)‖^2+c^2))
    (he : u • a+v • b = C (u • p+v • q)) (ht : ‖W (b-a)‖ ≤ 2*‖W (C (p-q))‖) :
    ‖W (u • p+v • q)‖^2 ≤ d^2*(‖W (y+B (u • p+v • q)-z)‖^2+c^2) := by
  have hi : u • (y-a+(B+C) p-z) + v • (y-b+(B+C) q-z) =
      y+B (u • p+v • q)-z := by
    calc
      _ = (u+v) • (y-z) + (B+C) (u • p+v • q) - (u • a+v • b) := by
        simp only [add_smul,smul_sub,smul_add,map_add,map_smul]
        abel
      _ = _ := by rw [huv,one_smul,he,LinearMap.add_apply]; abel
  rw [← hi]
  refine paired_transfer hu hv huv hp hq ?_
  rw [show (y-a+(B+C) p-z)-(y-b+(B+C) q-z) = (B+C) (p-q)+(b-a)
    by rw [map_sub]; abel,map_add,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h₂ := (fits_iff (by positivity)).mp h₀ (p-q)
  have h₃ := (fits_iff (by positivity)).mp h₁ (p-q)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left ht hd]

end Exciton.Glaze
