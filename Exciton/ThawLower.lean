module

public import Exciton.LedgeApply

/-! A quadratic lower bound on the symmetric weight at a finite twist. -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real
variable {S C e v l t p q s d : ℝ}

theorem sinh_lower (hx : 0 ≤ x) : x ≤ sinh x := by
  have hh : Monotone (fun y : ℝ => sinh y-y) :=
    monotone_of_hasDerivAt_nonneg (fun y => (hasDerivAt_sinh y).sub (hasDerivAt_id' y))
      (fun y => sub_nonneg.mpr (one_le_cosh y))
  have := hh hx
  simpa using this

theorem cosh_lower (x : ℝ) : 1+x^2/2 ≤ cosh x := by
  have ha := sinh_lower (show 0 ≤ |x|/2 by positivity)
  have hh := cosh_two_mul (|x|/2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ),cosh_sq] at hh
  have he : cosh |x| = cosh x := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,cosh_neg]
  nlinarith [sq_abs x,pow_le_pow_left₀ (by positivity) ha 2]

theorem exp_sides (x y : ℝ) : exp (x+y)+exp (x-y) = 2*exp x*cosh y := by
  rw [cosh_eq,sub_eq_add_neg,exp_add,exp_add]
  ring

theorem wide_lower (hc : |C| ≤ 1/32)
    (ha : C+S-1/10^8 ≤ p) (hb : C-S-1/10^8 ≤ q) :
    2+2*C-2/10^8+0.968*S^2 ≤ exp p + exp q := by
  let v := C-1/10^8
  have hh : 0.968 ≤ v+1 := by unfold v; linarith [abs_le.mp hc]
  refine le_trans ?_ (add_le_add (exp_le_exp.mpr (by unfold v; linarith : v+S ≤ p))
    (exp_le_exp.mpr (by unfold v; linarith : v-S ≤ q)))
  rw [exp_sides]
  have ht := mul_le_mul (add_one_le_exp v) (cosh_lower S) (by positivity) (exp_pos _).le
  have hv := mul_le_mul_of_nonneg_right hh (sq_nonneg S)
  unfold v at ht hv ⊢
  linarith

theorem narrow_price (ha : |v-r*S| ≤ r/10000) :
    v^2 ≤ 1.002*(r*S)^2 + r^2/100000 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs] at hh
  linarith [sq_nonneg (r*S-500*(v-r*S)),sq_nonneg r]

end Exciton.Glide
