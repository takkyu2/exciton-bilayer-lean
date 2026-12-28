module

public import Exciton.FloeTotal

/-! A bounded source coordinate with a quadratic remainder and an exact inner interval. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

def hinge (x : ℝ) := (max x 0)^2

def clip (x : ℝ) := x - 4*(hinge (x-1/8) - hinge (x-1/4)) +
    4*(hinge (-x-1/8) - hinge (-x-1/4))

def ramp (x : ℝ) := max (x-1/8) 0 - max (x-1/4) 0

def incline (x : ℝ) := 1 - 8*ramp x - 8*ramp (-x)

theorem hinge_near (x y : ℝ) :
    |hinge y - hinge x - 2*max x 0*(y-x)| ≤ (y-x)^2 := by
  unfold hinge
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]; simpa using sq_nonneg (y-x)
  · rw [max_eq_right hx,max_eq_left hy]; rw [abs_le]
    constructor <;> nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx,max_eq_right hy]; rw [abs_le]
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  rw [max_eq_left hx,max_eq_left hy,abs_le]
  constructor <;> nlinarith [sq_nonneg (y-x)]

theorem clip_eq (hx : x ∈ room) : clip x = x := by
  have h := abs_le.mp (mem.mp hx)
  simp only [clip,hinge,max_eq_right (show x-1/8 ≤ 0 by linarith),
    max_eq_right (show x-1/4 ≤ 0 by linarith),max_eq_right (show -x-1/8 ≤ 0 by linarith),
    max_eq_right (show -x-1/4 ≤ 0 by linarith)]
  ring

theorem clip_pos (hx : 0 ≤ x) : |clip x| ≤ 1/4 := by
  rcases le_total x (1/8) with h|h
  · rw [clip_eq (mem.mpr (by rwa [abs_of_nonneg hx])),abs_of_nonneg hx]; linarith
  unfold clip hinge
  rw [max_eq_right (by linarith : -x-1/8 ≤ 0),max_eq_right (by linarith : -x-1/4 ≤ 0),
    max_eq_left (by linarith : 0 ≤ x-1/8),abs_le]
  rcases le_total x (1/4) with hu|hu
  · rw [max_eq_right (by linarith : x-1/4 ≤ 0)]
    constructor <;> nlinarith [sq_nonneg (x-1/8),mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ x-1/8) (by linarith : x-1/4 ≤ 0)]
  rw [max_eq_left (by linarith : 0 ≤ x-1/4)]
  constructor <;> linarith

theorem clip_range (x : ℝ) : |clip x| ≤ 1/4 := by
  rcases le_total 0 x with hx|hx
  · exact clip_pos hx
  rw [← abs_neg,show -clip x = clip (-x) by unfold clip; rw [neg_neg]; ring]
  exact clip_pos (by linarith)

theorem ramp_range (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1/8 := by
  unfold ramp
  constructor
  · exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith [le_max_left (x-1/4) (0:ℝ)]) (by linarith [le_max_right (x-1/4) (0:ℝ)])

theorem abs_incline (x : ℝ) : |incline x| ≤ 1 := by
  rw [abs_le,incline]
  constructor <;> linarith only [ramp_range x,ramp_range (-x)]

theorem clip_tangent (x y : ℝ) : |clip y - clip x - incline x*(y-x)| ≤ 16*(y-x)^2 := by
  unfold clip incline ramp
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (hinge_near (x-1/8) (y-1/8)),
    abs_le.mp (hinge_near (x-1/4) (y-1/4)),abs_le.mp (hinge_near (-x-1/8) (-y-1/8)),
    abs_le.mp (hinge_near (-x-1/4) (-y-1/4))]

theorem clip_lip (x y : ℝ) : |clip y - clip x| ≤ 17*|y-x| := by
  rcases le_total |y-x| 1 with h|h
  · have ht := abs_le.mp (clip_tangent x y)
    have hu := abs_le.mp (show |incline x*(y-x)| ≤ |y-x| by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_incline _))
    have hs := mul_le_mul_of_nonneg_left h (abs_nonneg (y-x))
    rw [← sq,sq_abs] at hs
    rw [abs_le]; constructor <;> linarith only [ht,hu,hs]
  linarith only [abs_sub (clip y) (clip x),clip_range y,clip_range x,h]

theorem clip_bend (x u : ℝ) :
    |clip (x+u) + clip (x-u) - 2*clip x| ≤ 32*u^2 := by
  rw [abs_le]; constructor <;> linarith only [abs_le.mp (clip_tangent x (x+u)),
    abs_le.mp (clip_tangent x (x-u))]

end Saddle

end Exciton.Boreas.Vortex
