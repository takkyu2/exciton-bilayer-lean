module

public import Exciton.MicaBase

/-! Bound the gradient of a bounded potential and initialize a mixed observation column. -/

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

theorem Jet.quiet (j : Jet f g H D) (hd : D ≤ 1/2) (hk : ∀ x, |f x| ≤ K) : Quiet g := by
  have hk₀ := (abs_nonneg _).trans (hk 0)
  refine ⟨j.grad_cont,2*K+1,by positivity,fun x => ?_⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (x+s • g x))
    (fun s => dot (g x) (g (x+s • g x))) zero_lt_one
    (j.val_cont x _).continuousOn (fun s _ => j.value x _ s)
  simp only [one_smul,zero_smul,add_zero,sub_zero,div_one] at he
  have hh := j.lip x (g x) t
  rw [abs_of_pos ht.1] at hh
  have h₀ := mul_le_of_le_one_right (mul_nonneg j.nn (norm_nonneg (g x))) ht.2.le
  have h₁ := hh.trans (h₀.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))
  have h₂ := (neg_le_abs _).trans ((dot_abs (g x) _).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg (g x))))
  rw [map_sub,he,dot_self] at h₂
  linarith only [h₂,(abs_le.mp (hk (x+g x))).2,(abs_le.mp (hk x)).1,sq_nonneg (‖g x‖-1)]

theorem start_affine (h : ∀ y, ‖W (H x y)‖ ≤ (1/15000)*‖W y‖)
    (hc : ‖W (b x)‖ ≤ (1/100000)*‖W z‖)
    (hb : Fits W B (1/16)) : Graph W B (augment H b x) 0 (1/12500) ‖W z‖ := by
  refine (graph_iff (by norm_num)).mpr fun y => ?_
  rw [sub_zero]
  have he := (fits_iff (by norm_num)).mp hb (augment H b x y)
  have ht := gauge_lip W y (y+B (augment H b x y)) ‖W z‖
  rw [show y - (y+B (augment H b x y)) = -B (augment H b x y) by abel,map_neg,norm_neg] at ht
  have hh : ‖W (augment H b x y)‖ ≤ (1/15000)*‖W y‖+(1/100000)*‖W z‖ := by
    rw [augment,map_add]
    exact (norm_add_le ..).trans (add_le_add (h y) hc)
  linarith only [hh,he,ht,gauge_left W y ‖W z‖,gauge_right W y ‖W z‖,norm_nonneg (W z)]

end Exciton.Glaze
