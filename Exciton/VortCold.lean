module

public import Exciton.VortLiftSize

/-! The stopping constants are independent of lattice volume and the number of angular labels. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}


structure Cold (B : ℕ) (D R Λ : ℝ) : Prop extends ColdEnough B D Λ where
  late : 2100000 ≤ B
  top : Λ ≤ (2:ℝ)^generation B
  cap : R ≤ (2:ℝ)^generation B

theorem budget_le (hm : m+1 ≤ (2:ℕ)^k) (hn : n+1 ≤ (2:ℕ)^k) :
    budget m n ≤ 10000*((2:ℝ)^k)^8 := by
  have hh : (m:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast hm
  have he : (n:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast hn
  rw [budget,show (8:ℕ)=6+2 by decide,pow_add,mul_assoc]
  gcongr

theorem arithmetic_size {a c T : ℝ} (ht : 1 ≤ T) (ha : Λ ≤ T) (hl : 0 < Λ)
    (hc : a ≤ 10000*T^8) (hp : 0 ≤ a) (hb : c ≤ T * (3*T^2)) :
    200000000*Λ^2*a + 3*c ≤ (10000000*T^5)^2 := by
  have h₀ := zero_le_one.trans ht
  calc
    _ ≤ 200000000*T^2*(10000*T^8) + 3*(T * (3*T^2)) := by gcongr
    _ = 2000000000000*T^10 + 9*T^3 := by ring
    _ ≤ _ := by
      have he := pow_le_pow_right₀ ht (by decide : 3 ≤ 10)
      linarith only [he,show 0 ≤ T^10 by positivity]

theorem Good.norm_lift (h : Good B n D R P) (hd : Coeff A) (hc : Cold B D R Λ)
    (hr : P.ready B n) (he : cost b univ ≤ budget P.mass (3*n)) :
    ‖lift A Λ b P.val.2‖ ≤ 10000000*((2:ℝ)^generation n)^5 := by
  have hh := hr.1.room hc.late
  have ht : (2:ℝ)^generation B ≤ (2:ℝ)^generation n :=
    pow_le_pow_right₀ (by norm_num) (generation_mono hr.1.1)
  have hm : (P.mass:ℝ) ≤ (2:ℝ)^generation n := by
    exact_mod_cast Nat.le_of_succ_le hh.1
  have hb := (h.mark_cost hd.dim (hc.cap.trans ht)).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  exact (lift_size hd Λ b P.val.2).trans (arithmetic_size (one_le_pow₀ (by norm_num))
    (hc.top.trans ht) hc.positive (he.trans (budget_le hh.1 hh.2)) (cost_nn ..) hb)

theorem headroom_le : headroom ≤ (2:ℝ)^80 := by
  have he : Real.exp 1 ≤ (2:ℝ)^2 := by linarith only [Real.exp_one_lt_d9]
  rw [headroom,show (40:ℝ)=(40:ℕ)*1 by norm_num,Real.exp_nat_mul,
    show (80:ℕ) = 2*40 by decide,pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _

theorem allowance (hk : 1000 ≤ k) :
    10 * (10000000*((2:ℝ)^k)^5) ≤ limit k * 2^(8*k) := by
  have he : 27 + 5*k + 8 + 80 + k ≤ 8*k := by omega
  rw [limit,div_mul_eq_mul_div,div_pow,one_pow,div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by exact mul_pos (by norm_num) headroom_pos),le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((2:ℝ)^27 * (2^k)^5) * (2^8*2^80) * 2^k := by
      rw [← mul_assoc (10:ℝ)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (mul_le_mul (by norm_num) headroom_le headroom_pos.le (by positivity))
        (mul_nonneg (by norm_num) headroom_pos.le) (by positivity)) (by positivity)
    _ = (2:ℝ)^(27 + 5*k + 8 + 80 + k) := by
      rw [← pow_mul,Nat.mul_comm k 5,← pow_add,← pow_add,← pow_add,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

end Exciton.Boreas.Vortex
