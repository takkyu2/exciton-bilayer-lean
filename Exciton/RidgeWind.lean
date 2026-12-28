module

public import Exciton.RidgeCoat

/-! Measured variation of the flat envelope at a strictly earlier radius. -/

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


omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem range_earlier (h : m < n) (x y : Point N) : rangeD n x y ≤ rangeD m x y / 16 := by
  rw [rangeD,rangeD,div_div]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by have := rr_pos m; positivity)
    (by have := rad_far h; exact_mod_cast (show rad m*16 ≤ rad n by omega))

theorem Coat.ratio (h : Coat n o u) (hm : m < n) (x y : Point N) :
    u x ≤ exp (12 + rangeD m x y / 16) * u y := by
  refine (h.hi _).trans ((le_trans ?_ (mul_le_mul_of_nonneg_left (h.lo y) (exp_pos _).le)))
  rw [← exp_add,exp_le_exp]
  linarith only [range_tri n o x y,range_earlier hm x y]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Coat.pos (h : Coat n o u) (x : Point N) : 0 < u x := (exp_pos _).trans_le (h.lo _)

theorem Band.empty (h : Band o F) (hx : 4*rad n < distance o x) : bonus F n x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : rad n ≤ rad (n+1) := rad_mono (Nat.le_succ _)
    have hh : x ∉ F n := fun hy => by have := mem_ball.mp ((h n).2 hy); omega
    rw [bonus,ih (by omega),ite_eq_right hh,mul_zero,add_zero]

theorem Band.product (h : Band o F) (hc : Coat n o u) (x : Point N) :
    (focus u F n x)^2 = (u x)^2 * (bonus F n x + 1) := by
  rw [focus_sq]
  rcases le_or_gt (distance o x) (4*rad n) with ht|ht
  · rw [hc.one _ ht,one_pow,one_mul,add_comm]
  rw [h.empty ht,zero_add,mul_one,add_zero]

theorem Band.lower (h : Band o F) (hc : Coat n o u) (x : Point N) (hx : x ∈ F n) :
    u x = 1 := hc.one x (mem_ball.mp ((h n).2 hx))

theorem Coat.den (h : Coat n o u) (hs : Band o F) (x : Point N) :
    focus u F n x ≤ exp (12 + n - rangeD n o x) := by
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [hs.product h,show (12:ℝ)+n-rangeD n o x=12-rangeD n o x+n by ring,exp_add,mul_pow]
  refine mul_le_mul (pow_le_pow_left₀ (h.pos x).le (h.hi x) _) ((bonus_top ..).trans ?_)
    (by have := bonus_nn F n x; positivity) (by positivity)
  rw [show exp (n:ℝ) = exp 1 ^ n by rw [← exp_nat_mul,mul_one],← pow_right_comm]
  exact pow_le_pow_left₀ (by norm_num) (by nlinarith [Real.exp_one_gt_d9]) _

end Exciton.Boreas
