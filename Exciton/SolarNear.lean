module

public import Exciton.SolarScore

/-! Quadratic upper bounds for the logarithm of the finite product on half a period. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem cos_lower (hx : x ∈ Set.Icc 0 π) : x^2/8 ≤ 1-cos x := by
  have hh := mul_le_sin (show 0 ≤ x/2 by linarith only [hx.1])
    (show x/2 ≤ π/2 by linarith only [hx.2])
  rw [show 2/π*(x/2) = x/π by ring] at hh
  have hs : x/4 ≤ sin (x/2) := (div_le_div_of_nonneg_left hx.1 pi_pos pi_le_four).trans hh
  have he := cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [he,sin_sq_add_cos_sq (x/2),
    pow_le_pow_left₀ (show 0 ≤ x/4 by linarith only [hx.1]) hs 2]

theorem cost_lower (hR : 0 < R) (hy : y ∈ Set.Icc 0 (period R/2)) :
    y^2/8 ≤ cost R y := by
  have he : y/R ≤ π := (div_le_iff₀ hR).mpr (hy.2.trans (le_of_eq (by unfold period; ring)))
  have hh := cos_lower ⟨div_nonneg hy.1 hR.le,he⟩
  unfold cost density
  convert mul_le_mul_of_nonneg_left hh (sq_nonneg R) using 1
  field_simp

theorem Mesh.advance_le (q : Mesh R h n) (hy : y ∈ Set.Icc 0 (period R)) :
    Solis.advance R h n y - mass R y ≤
      Solis.advance R h n 0 + (h^2 + 2/(h*R))*y := by
  rcases hy.1.eq_or_lt with he|he
  · simp [← he,mass_zero]
  have hd (x : ℝ) := (advance_deriv R h n x).fun_sub (mass_deriv q.pos x)
  obtain ⟨t,ht,h₀⟩ := exists_hasDerivAt_eq_slope _ _ he
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  rw [mass_zero,sub_zero,sub_zero] at h₀
  have ht' := (le_abs_self _).trans (q.curve (y:=t) ⟨ht.1.le,ht.2.le.trans hy.2⟩)
  rw [h₀,div_le_iff₀ he] at ht'
  linarith

theorem Mesh.score_le (q : Mesh R h n) (hy : y ∈ Set.Icc 0 (period R)) :
    Solis.score R h n y - primitive R y ≤
      Solis.score R h n 0 + (Solis.advance R h n 0 + (h^2 + 2/(h*R))*y)*y := by
  rcases hy.1.eq_or_lt with he|he
  · simp [← he,primitive,cost,den_zero]
  have hd (x : ℝ) := (score_deriv R h n x).fun_sub (primitive_deriv (R:=R) x)
  obtain ⟨t,ht,h₀⟩ := exists_hasDerivAt_eq_slope _ _ he
    (continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).continuousOn
    (fun t _ => hd t)
  rw [show primitive R 0 = 0 by simp [primitive,cost,den_zero],sub_zero,sub_zero] at h₀
  have hR := q.pos
  have hh := q.step
  have ht' := (q.advance_le (y:=t) ⟨ht.1.le,ht.2.le.trans hy.2⟩).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le (by positivity)) _)
  rw [h₀,div_le_iff₀ he] at ht'
  linarith

end Exciton.Solis
