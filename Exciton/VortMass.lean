module

public import Exciton.VortSeed

/-! The squared integer mass is controlled by every real primitive of the curl. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {b : ι → Point N → ℝ} {q : Faces N}

theorem curl_bound (h : realizes b q univ) (x : Point N) (i j : ι) :
    ((q x i j).natAbs:ℝ)^2 ≤
    4 * (strength b (x + Torus.unit N i) + strength b (x + Torus.unit N j)
        + 2*strength b x) := by
  rw [show ((q x i j).natAbs:ℝ) = |(q x i j:ℝ)| by simp,sq_abs,← h x (mem_univ _) i j,rcurl,fd,fd]
  have ht (a c d e : ℝ) : (a-c-(d-e))^2 ≤ 4*(a^2+c^2+d^2+e^2) := by
    nlinarith only [sq_nonneg (a+c),sq_nonneg (d+e),sq_nonneg ((a-c)+(d-e))]
  refine (ht ..).trans ?_
  linarith only [single_sq b (x+Torus.unit N i) j,single_sq b (x+Torus.unit N j) i,
    single_sq b x i,single_sq b x j]

theorem curl_total (h : realizes b q univ) (i j : ι) :
    (∑ x, ((q x i j).natAbs:ℝ)^2) ≤ 16 * cost b univ := by
  have hh := sum_le_sum (s:=univ) fun x _ => curl_bound h x i j
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_move i (strength b),sum_move j (strength b)] at hh
  unfold cost
  linarith only [hh]

theorem mag_bound (h : realizes b q univ) (hd : Fintype.card ι ≤ 3) :
    (mag q:ℝ) ≤ 144 * cost b univ := by
  simp only [mag,Nat.cast_sum,Nat.cast_pow]
  rw [sum_comm]
  have aux (i : ι) : (∑ x, ∑ j, ((q x i j).natAbs:ℝ)^2) ≤ 48 * cost b univ := by
    rw [sum_comm]
    have he := sum_le_sum (s:=univ) fun j _ => curl_total h i j
    rw [sum_const,nsmul_eq_mul,card_univ] at he
    exact he.trans (by
      have hh : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
      linarith only [mul_le_mul_of_nonneg_right hh (cost_nn b univ)])
  have he := sum_le_sum (s:=univ) fun i _ => aux i
  rw [sum_const,nsmul_eq_mul,card_univ] at he
  exact he.trans (by
    have hh : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_right hh (cost_nn b univ)])

end Exciton.Boreas.Vortex
