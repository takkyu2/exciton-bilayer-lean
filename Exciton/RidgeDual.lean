module

public import Exciton.BorealSheet

/-! Dual weighted norm and control of all suffix covariances from bounds along prefixes. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}


theorem cov_dual (hw : ∀ x y, dot (W x) (B y) = dot x y) (hd : 0 ≤ d)
    (h : ∀ x, ‖W (cov l x)‖ ≤ d * ‖W x‖)
    (hb : ∀ x, W (B x) = x) (x : E) : ‖B (cov l x)‖ ≤ d * ‖B x‖ := by
  set y := B (cov l x)
  rcases eq_or_ne ‖y‖ 0 with hy|hy
  · rw [hy]; positivity
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))
  rw [← sq,← dot_self]
  have he : dot y y = dot (W (cov l (B y))) (B x) := by
    rw [hw,← dot_cov,← hw (B y),hb]
  rw [he]
  refine (le_abs_self _).trans ((dot_abs ..).trans ?_)
  rw [mul_left_comm _ d]
  exact (mul_le_mul_of_nonneg_right (h (B y)) (norm_nonneg _)).trans_eq (by rw [hb,mul_assoc])

theorem cov_safe (h : ∀ u v, l = u++v → ∀ x, ‖W (cov (m++u) x)‖ ≤ 4 * ‖W x‖) :
    Safe W 0 l (1/16) := by
  intro u v he
  rw [zero_add]
  apply (fits_iff (by norm_num)).mpr
  intro x
  have hh := h l [] (List.append_nil l).symm x
  rw [he,← List.append_assoc,cov_append,LinearMap.add_apply,map_add] at hh
  have ht := norm_sub_le (W (cov v x)+W (cov (m++u) x)) (W (cov (m++u) x))
  rw [add_sub_cancel_right] at ht
  linarith only [hh,ht,h u v he x,norm_nonneg (W x)]

end Exciton.Glaze
