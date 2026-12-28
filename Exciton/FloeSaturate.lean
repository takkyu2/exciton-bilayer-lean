module

public import Exciton.FloeRectangle
public import Exciton.CrestBend

/-! Propagate curvature through the saturated real source coordinate. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

theorem saturate (hm : 0 ≤ M)
    (hl : ∀ x y, |x| ≤ 1/4 → |y| ≤ 1/4 → |H y-H x| ≤ 8*M*|y-x|)
    (hb : ∀ x t, |x| ≤ 1/4 → |t| ≤ 1 → |H (x+t)+H (x-t)-2*H x| ≤ 128*M*t^2) :
    Bend (fun x => H (clip x)) (40000*M) := by
  intro x u
  let a := clip (x+u)
  let b := clip (x-u)
  let z := (a+b)/2
  let v := (a-b)/2
  have ha : |a| ≤ 1/4 := clip_range _
  have h₁ : |b| ≤ 1/4 := clip_range _
  have hz : |z| ≤ 1/4 := by
    unfold z
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ha,h₁,abs_add_le a b]
  have hv : |v| ≤ 1 := by
    unfold v
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [ha,h₁,abs_sub a b]
  have h₂ : |v| ≤ 17*|u| := by
    unfold v a b
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have he := clip_lip (x-u) (x+u)
    rw [show x+u-(x-u) = 2*u by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
    linarith only [he]
  have h₃ : |z-clip x| ≤ 16*u^2 := by
    rw [abs_le]; unfold z a b
    constructor <;> linarith only [abs_le.mp (clip_bend x u)]
  have h₄ := hb z v hz hv
  rw [show z+v = a by unfold z v; ring,show z-v = b by unfold z v; ring] at h₄
  have h₅ := pow_le_pow_left₀ (abs_nonneg v) h₂ 2
  rw [sq_abs,mul_pow,sq_abs] at h₅
  have h₆ := (hl _ _ (clip_range x) hz).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  change |H a+H b-2*H (clip x)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₄,abs_le.mp h₆,
    mul_le_mul_of_nonneg_left h₅ hm,mul_nonneg hm (sq_nonneg u)]

end Saddle

end Exciton.Boreas.Vortex
