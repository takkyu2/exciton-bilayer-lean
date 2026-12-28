module

public import Exciton.VortTwin

/-! A planar transport field for the difference of two product distributions. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


def bridge (i j : ι) (o : Point N) (l : ℕ) (y : Point N) (r : ℕ)
    (z : Point N) (s : ℕ) (k : ι) (x : Point N) :=
  if k = j then ramp o l y r z s i x * strip y r j x
  else -(ramp o l y r z s j x * strip z s i x)

omit [Fintype ι] in
theorem bridge_curl (h : i ≠ j) (o : Point N) (l : ℕ) (y : Point N) (r : ℕ)
    (z : Point N) (s : ℕ) (x : Point N) :
    rcurl (bridge i j o l y r z s) x i j = profile i j y r x - profile i j z s x := by
  have hi := congrFun (ramp_diff o l y r z s i) x
  have hj := congrFun (ramp_diff o l y r z s j) x
  simp only [diff,Pi.sub_apply] at hi hj
  simp only [rcurl,fd,bridge,ite_true,h,ite_false,strip_step y r x h.symm,
    strip_step z s x h,profile]
  linear_combination strip y r j x * hi + strip z s i x * hj

omit [Fintype ι] in
theorem bridge_bound (i j : ι) (o : Point N) (l : ℕ) (y z : Point N) (hw : 0 < w)
    (ha : w ≤ r+1) (hb : w ≤ s+1) (hr : r < N j) (hs : s < N i) (k : ι) (x : Point N) :
    |bridge i j o l y r z s k x| ≤ 2*(w:ℝ)⁻¹ := by
  unfold bridge
  split
  · rw [abs_mul]
    exact mul_le_mul (ramp_bound ..) (strip_bound y x ha hw hr) (abs_nonneg _) (by norm_num)
  rw [abs_neg,abs_mul]
  exact mul_le_mul (ramp_bound ..) (strip_bound z x hb hw hs) (abs_nonneg _) (by norm_num)

theorem bridge_box (h : Twin i j) (ha : distance o y + r ≤ l) (hb : distance o z + s ≤ l)
    (k : ι) : boxed o (l+1) (bridge i j o l y r z s k) := by
  intro x a hx
  unfold bridge
  rcases h.covers a with he|he <;> rw [he] at hx
  · rw [ramp_out ha hb hx,strip_out hb (show l < Plane.rad (x i-o i) by omega)]
    simp
  rw [ramp_out ha hb hx,strip_out ha (show l < Plane.rad (x j-o j) by omega)]
  simp

theorem bridge_cost (h : Twin i j) (hd : Fintype.card ι = 2) (hw : 0 < w)
    (ha : w ≤ r+1) (hb : w ≤ s+1) (hr : r < N j) (hs : s < N i)
    (ht : distance o y + r ≤ 2*w) (hu : distance o z + s ≤ 2*w) :
    cost (bridge i j o (2*w) y r z s) univ ≤ 5000 := by
  have hs' (k x) (hx : x ∉ ball o (3*(2*w+1))) : bridge i j o (2*w) y r z s k x = 0 :=
    (bridge_box h ht hu k).ball (by omega) (lt_of_not_ge fun e => hx (mem_ball.mpr e))
  refine (cost_support (by omega) hs' (bridge_bound i j _ _ _ _ hw ha hb hr hs)).trans ?_
  have hc : (ball o (3*(2*w+1))).card ≤ (19*w)^2 :=
    (h.volume _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have hp : 0 < (w:ℝ) := by positivity
  have hh : ((ball o (3*(2*w+1))).card:ℝ) ≤ (19*(w:ℝ))^2 := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 3*(2*(w:ℝ)⁻¹)^2)).trans ?_
  field_simp
  norm_num

end Exciton.Boreas.Vortex
