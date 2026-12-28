module

public import Exciton.ThawUpper

/-! Transfer a fixed energy decrease to a small symmetric difference with its exact denominator. -/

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

theorem more_small (hr : r ≤ 1/1000)
    (hc : |C| ≤ 1/32) (he : |e-C*r^2| ≤ r^2/10^7)
    (hv : |v| ≤ 1/1000) (ha : |v-r*S| ≤ r/10000)
    (hp : C+S-1/10^8 ≤ p) (hq : C-S-1/10^8 ≤ q)
    (ht : |t| ≤ 1/10^10) :
    exp t*(exp (e+v)+exp (e-v)-(2-r^2/1000)) ≤
      1.051*r^2*(exp p+exp q-(2-1/130)) := by
  have hh := narrow_upper hr hc he hv ha
  have hm : 2*C+1/10000+1.005*S^2+1/1000 ≤ 1.05*(exp p+exp q)-2.095 := by
    linarith [wide_lower hc hp hq,(abs_le.mp hc).1,sq_nonneg S]
  have h₁ : exp (e+v)+exp (e-v)-(2-r^2/1000) ≤ r^2*(1.05*(exp p+exp q)-2.095) := by
    linarith only [hh,mul_le_mul_of_nonneg_left hm (sq_nonneg r)]
  have hd := Real.abs_exp_sub_one_le (ht.trans (by norm_num : (1:ℝ)/10^10 ≤ 1))
  have h₂ : exp t ≤ 1.00001 := by linarith [(abs_le.mp hd).2]
  have h₃ : exp t*(1.05*(exp p+exp q)-2.095) ≤ 1.051*(exp p+exp q-(2-1/130)) := by
    have hz := add_pos (exp_pos p) (exp_pos q)
    linarith only [hz,mul_le_mul_of_nonneg_right h₂ hz.le,(abs_le.mp hd).1,ht]
  exact (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans (by
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg r)])

theorem compare_exp (hr : r ≤ 1/1000)
    (hc : |C| ≤ 1/32) (he : |(a+b)/2-C*r^2| ≤ r^2/10^7)
    (hv : |(a-b)/2| ≤ 1/1000) (ha : |(a-b)/2-r*S| ≤ r/10000)
    (hp : C+S-1/10^8 ≤ p) (hq : C-S-1/10^8 ≤ q)
    (ht : |t-s| ≤ 1/10^10) :
    exp (t+a)+exp (t+b)-(2-r^2/1000)*exp t ≤
      1.051*r^2*(exp (s+p)+exp (s+q)-(2-1/130)*exp s) := by
  have hh := more_small hr hc he hv ha hp hq ht
  rw [show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2-(a-b)/2 = b by ring,
    exp_sub,div_mul_eq_mul_div,div_le_iff₀ (exp_pos s)] at hh
  rw [exp_add,exp_add,exp_add,exp_add]
  linarith only [hh]

end Exciton.Glide
