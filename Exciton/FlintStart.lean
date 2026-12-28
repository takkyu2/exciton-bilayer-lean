module

public import Exciton.FlintFrame

/-! Initialize the scalar entry at zero using a pair of dual spatial weights. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {k : E → ℝ} {b' : E → E}

theorem corner_scalar (hc : 0 ≤ c) (_hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (h₁ : v ≤ 1/12000*(u+c)) (h₂ : u ≤ d + 16*v) (h₃ : |s| ≤ c/12000*u) :
    0 ≤ (1/16:ℝ)^2*(d^2+c^2)-v^2+s := by
  have he : u ≤ 2*(d+c) := by linarith only [hc,hd,h₁,h₂]
  have hr : v ≤ 1/4000*(d+c) := by linarith only [hd,h₁,he]
  have hh := mul_le_mul_of_nonneg_left he hc
  linarith only [(abs_le.mp h₃).1,hh,pow_le_pow_left₀ hv hr 2,sq_nonneg (d-c),sq_nonneg c,
    sq_nonneg d]

theorem start_corner (hw : Fits W B (1/16)) (hc : 0 ≤ c)
    (he : ∀ x y, ‖W (H x y)‖ ≤ 1/12000*‖W y‖)
    (hb : ∀ x, ‖W (b x)‖ ≤ 1/12000*c)
    (ht : ∀ x y, |dot y (b' x)| ≤ c/12000*‖W y‖) :
    Cornered W B (1/16) c H b b' (fun _ => 0) := by
  intro x y
  rw [margin,joined,add_zero]
  apply corner_scalar hc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) _ _ (ht x y)
  · rw [augment,map_add,mul_add]
    exact (norm_add_le ..).trans (add_le_add (he _ _) (hb _))
  let v := augment H b x y
  have hh := norm_sub_le (W (y+B v)) (W (B v))
  rw [← map_sub,add_sub_cancel_right] at hh
  have hf := (fits_iff (by norm_num)).mp hw v
  change ‖W y‖ ≤ ‖W (y+B v)‖+16*‖W v‖
  linarith only [hh,hf]

theorem Traced.signed_column (hh : Traced h b') (t : ℝ) :
    Traced (fun x => h x*t) (fun x => t • b' x) := by
  simpa only [mul_comm t] using hh.scale t

end Exciton.Glaze
