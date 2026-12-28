module

public import Exciton.ThawLower

/-! A quadratic upper bound for a small symmetric step with no bound on the finite-step slope. -/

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

theorem narrow_upper (hr' : r ≤ 1/1000)
    (hc : |C| ≤ 1/32) (he : |e-C*r^2| ≤ r^2/10^7)
    (hv : |v| ≤ 1/1000) (ha : |v-r*S| ≤ r/10000) :
    exp (e+v)+exp (e-v) ≤ 2+r^2*(2*C+1/10000+1.005*S^2) := by
  let u := e+v^2/2
  have h₁ : |e| ≤ r^2/20 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg r,abs_le.mp he,
      mul_le_mul_of_nonneg_right (abs_le.mp hc).1 (sq_nonneg r),
      mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (sq_nonneg r)]
  have h₂ : r^2 ≤ 1/10^6 := by nlinarith [abs_nonneg (v-r*S)]
  have h₃ : v^2 ≤ 1/10^6 := by nlinarith [abs_le.mp hv]
  have hu : |u| ≤ 1 := by
    unfold u; rw [abs_le]; constructor <;> linarith [abs_le.mp h₁,sq_nonneg v]
  have hu' : u^2 ≤ r^2/10^7+v^2/10000 := by
    have hs := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    rw [sq_abs] at hs
    unfold u
    linarith only [hs,sq_nonneg (e-v^2/2),sq_nonneg r,sq_nonneg v,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),mul_le_mul_of_nonneg_right h₃ (sq_nonneg v)]
  have hb := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  rw [exp_sides]
  refine (mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq v) (by positivity : 0 ≤ 2*exp e)).trans ?_
  rw [mul_assoc,← exp_add]
  change 2*exp u ≤ _
  have hm := narrow_price ha
  have hd : u = e+v^2/2 := rfl
  linarith only [hb,hu',hd,hm,(abs_le.mp he).2,sq_nonneg r,sq_nonneg (r*S)]

end Exciton.Glide
