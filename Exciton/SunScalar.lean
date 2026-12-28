module

public import Exciton.SunTail

/-! A common summable bound for the first three terms of the Taylor expansion. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


theorem scalar_decay {k : ℕ} (hs : 0 ≤ x) (hk : 8*(k:ℝ) ≤ x) (hy : -1 ≤ y)
    (ha : 0 ≤ a) :
    exp (-(x^2)/2-x*y-a) ≤ exp (-(x^2)/8) * (9 * ((1/2:ℝ)^k)) * exp (-(x^2)/8) := by
  have ht : -(x^2)/2-x*y-a ≤ -(x^2)/8 + (2+(k:ℝ)*(-1)) + -(x^2)/8 := by
    linarith only [sq_nonneg (x-2),sq_nonneg (x-4),mul_le_mul_of_nonneg_left hy hs,ha,hk]
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  refine (exp_le_exp.mpr ht).trans ?_
  rw [exp_add,exp_add,exp_add,exp_nat_mul]
  have h₁ : exp 2 ≤ 9 := by
    rw [show (2:ℝ)=1+1 by norm_num,exp_add,← sq,show (9:ℝ)=3^2 by norm_num]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  gcongr

theorem scalar_price (x L : ℝ) :
    exp (-(x^2)/8) * (2*x^2+4*L^2+2) ≤ 18+4*L^2 := by
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (x^2/8)) (exp_pos (-(x^2)/8)).le
  rw [← exp_add,neg_div,add_neg_cancel,exp_zero,← neg_div] at ht
  have hh := exp_le_one_iff.mpr (show -(x^2)/8 ≤ 0 by linarith only [sq_nonneg x])
  linarith only [ht,mul_le_mul_of_nonneg_right hh (sq_nonneg L),exp_pos (-(x^2)/8)]

theorem scalar_three (ha : 0 ≤ a) (ha' : a ≤ L) (hb : 0 ≤ b) (hb' : b ≤ L) (t : ℝ) :
    1 ≤ 2*t^2 + 4*L^2 + 2 ∧ |-t-a| ≤ 2*t^2+4*L^2+2 ∧
    |(-t-a)^2-b| ≤ 2*t^2+4*L^2+2 := by
  have ht := pow_le_pow_left₀ ha ha' 2
  have hu : (-t-a)^2 ≤ 2*t^2+2*L^2 := by linarith only [ht,sq_nonneg (t-a)]
  refine ⟨by linarith only [sq_nonneg t,sq_nonneg L],abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hu,sq_nonneg (-t-a),sq_nonneg (-t-a+1),sq_nonneg L]
  · linarith only [hu,sq_nonneg (-t-a),sq_nonneg (-t-a-1),sq_nonneg L]
  · linarith only [hb',sq_nonneg (-t-a),sq_nonneg t,sq_nonneg L,sq_nonneg (L-1)]
  linarith only [hu,hb,sq_nonneg L]

theorem Mesh.num (q : Mesh R h n) : 0 < n := by
  by_contra! hn
  have he := q.length
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at he
  exact (period_pos q.pos).ne he

theorem Fine.long (q : Fine R h n d x) : 8*d ≤ period R := by
  have hh := q.start_far 0 q.num (show 0 ≤ 2*x by linarith only [q.large,q.extent]) q.width
  have hi := q.node_mass 0 q.num
  have ht : h ≤ period R := q.length ▸ le_mul_of_one_le_left q.step.le
    (by exact_mod_cast q.num : (1:ℝ) ≤ n)
  have hx : node R h 0 ≤ period R := by
    rw [← (mass_strict q.pos).le_iff_le,hi,mass_full q.pos,Nat.cast_zero]
    linarith only [ht,q.step]
  linarith only [q.large,q.extent,hh,hx]

end Exciton.Solis
