module

public import Exciton.Saddle

/-! On the angular square the real leading exponent is negative quadratic, and its error can be paid by halving both angles. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Complex

theorem angle_sq {t : ℝ} (ht : |t| ≤ π) : t^2 ≤ 8 * (1 - Real.cos t) := by
  have hp : (1:ℝ)/2 ≤ 2/π := by rw [le_div_iff₀ Real.pi_pos]; linarith [pi_le_four]
  have hs := (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ |t|/2)).trans
    (Real.mul_le_sin (by positivity) (by linarith))
  have he := Real.sin_sq_eq_half_sub (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs] at he
  have h := pow_le_pow_left₀ (by positivity) hs 2
  rw [← sq_abs t]
  nlinarith

theorem angle_half {t : ℝ} (ht : |t| ≤ π) :
    2 * (1 - Real.cos (t/2)) ≤ 1 - Real.cos t := by
  have hc := Real.cos_nonneg_of_mem_Icc
    (show t/2 ∈ Set.Icc (-(π/2)) (π/2) by rw [Set.mem_Icc]; constructor <;> linarith [abs_le.mp ht])
  have he := Real.cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  nlinarith [Real.cos_le_one (t/2)]

def loss (k : Tilt) (θ : Tilt) :=
  k false * (1 - Real.cos (θ false)) + k true * (1 - Real.cos (θ true))

def half (θ : Tilt) : Tilt := fun b => θ b / 2

def size (θ : Tilt) := |θ false| + |θ true|

variable {θ k : Tilt} {a : ℝ}

theorem loss_nonneg (hk : ∀ b, 0 ≤ k b) (θ : Tilt) : 0 ≤ loss k θ := by
  exact add_nonneg (mul_nonneg (hk _) (sub_nonneg.mpr (Real.cos_le_one _)))
    (mul_nonneg (hk _) (sub_nonneg.mpr (Real.cos_le_one _)))

theorem loss_half (hk : ∀ b, 0 ≤ k b) (hθ : ∀ b, |θ b| ≤ π) :
    2 * loss k (half θ) ≤ loss k θ := by
  unfold loss half
  linarith [mul_le_mul_of_nonneg_left (angle_half (hθ false)) (hk false),
    mul_le_mul_of_nonneg_left (angle_half (hθ true)) (hk true)]

theorem size_loss (ha : 0 ≤ a) (hk : ∀ b, a ≤ k b) (hθ : ∀ b, |θ b| ≤ π) :
    a * size θ ^ 2 ≤ 16 * loss k θ := by
  have hs : size θ ^ 2 ≤ 2 * ((θ false)^2 + (θ true)^2) := by
    unfold size
    nlinarith [sq_nonneg (|θ false| - |θ true|),sq_abs (θ false),sq_abs (θ true)]
  have hl (b) := (mul_le_mul_of_nonneg_left (angle_sq (hθ b)) ha).trans
    (mul_le_mul_of_nonneg_right (hk b) (by linarith [Real.cos_le_one (θ b)]))
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hs ha,hl false,hl true]

theorem exp_deflection (w : ℂ) :
    ‖cexp w - 1‖ ≤ Real.exp ‖w‖ * ‖w‖ := by
  have h : ∀ z ∈ Metric.closedBall (0:ℂ) ‖w‖, ‖deriv cexp z‖ ≤ Real.exp ‖w‖ := by
    intro z hz
    rw [(Complex.hasDerivAt_exp z).deriv,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by simpa using hz))
  simpa using (convex_closedBall (0:ℂ) ‖w‖).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (Complex.hasDerivAt_exp z).differentiableAt) h
    (Metric.mem_closedBall_self (norm_nonneg w)) (show w ∈ Metric.closedBall (0:ℂ) ‖w‖ by simp)

theorem exp_loss {D E : ℝ} {z : ℂ} (hd : 0 ≤ D) (he : 2*E ≤ D)
    (hz : ‖z + ↑D‖ ≤ D/128) :
    ‖cexp z - ↑(Real.exp (-D))‖ ≤ Real.exp (-E) / 32 := by
  let w := z + ↑D
  have hh : cexp z - ↑(Real.exp (-D)) = cexp (-↑D) * (cexp w - 1) := by
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_exp,ofReal_neg,
      show -(D:ℂ) + w = z by unfold w; ring]
  rw [hh,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  apply (mul_le_mul_of_nonneg_left (exp_deflection w) (Real.exp_pos _).le).trans
  have hd' : ‖w‖ ≤ Real.exp (D/4) / 32 := by
    unfold w
    linarith [Real.add_one_le_exp (D/4)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.exp_le_exp.mpr
  unfold w
  linarith

end Exciton.Cold
