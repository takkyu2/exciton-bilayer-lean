module

public import Exciton.SquallLattice

/-! Residual labels and nearest winding sectors in dimensions at most three. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {J : Type} [Fintype J]


variable {I : Type} [Fintype I]

theorem sum_decay (c : I → J → ℤ) (s : Finset (I × (J → ℤ))) :
    ∑ a ∈ s, decay (a.2-c a.1) ≤ Fintype.card I * (4:ℝ)^Fintype.card J := by
  classical
  let v := s.image Prod.snd
  have ht : s ⊆ univ ×ˢ v := fun a ha =>
    mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
  refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by unfold decay; positivity)).trans ?_
  rw [sum_product]
  exact (sum_le_sum (fun i _ => lattice_shift (c i) v)).trans (by simp [nsmul_eq_mul])

theorem has_decay {F : I × (J → ℤ) → ℝ} {a : ℝ}
    (c : I → J → ℤ) (ha : 0 ≤ a) (hf : ∀ i, 0 ≤ F i)
    (h : ∀ i, F i ≤ a * decay (i.2-c i.1)) :
    ∃ v, HasSum F v ∧ v ≤ a * (Fintype.card I * (4:ℝ)^Fintype.card J) := by
  have hb (s : Finset (I × (J → ℤ))) :
      ∑ i ∈ s, F i ≤ a * (Fintype.card I * (4:ℝ)^Fintype.card J) := by
    refine (sum_le_sum (fun i _ => h i)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_decay c s) ha
  have hs := summable_of_sum_le (show 0 ≤ F from hf) hb
  exact ⟨_,hs.hasSum,hs.tsum_le_of_sum_le hb⟩

theorem travel_one {w : J → ℤ} (h : w ≠ 0) : 1 ≤ travel w := by
  by_contra! hh
  apply h
  funext i
  have hi : (w i).natAbs ≤ travel w :=
    single_le_sum (f:=fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact Int.natAbs_eq_zero.mp (by omega)

theorem round_sq {a : ℝ} {n : ℤ} (ha : |a+(n:ℝ)| ≤ 1/2) (k : ℤ) :
    ((k-n).natAbs : ℝ) ≤ 4 * (a+(k:ℝ))^2 := by
  have hn : ((k-n).natAbs:ℝ) = |(k:ℝ)-n| := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs (k-n))
    simpa only [Int.cast_natCast,Int.cast_abs,Int.cast_sub] using hh
  have hh : |(k:ℝ)-n| ≤ 2*|a+(k:ℝ)| := by
    by_cases he : k = n
    · rw [he,sub_self,abs_zero]; positivity
    have hi : 1 ≤ (k-n).natAbs := by omega
    have hk : 1 ≤ |(k:ℝ)-n| := by rw [← hn]; exact_mod_cast hi
    have ht := abs_sub (a+(k:ℝ)) (a+(n:ℝ))
    rw [add_sub_add_left_eq_sub] at ht
    linarith
  have he : ((k-n).natAbs:ℝ) ≤ ((k-n).natAbs:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hf := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [← hn,mul_pow,sq_abs] at hf
  exact he.trans (by linarith)

theorem nearest (a : ℝ) : ∃ n : ℤ, |a+(n:ℝ)| ≤ 1/2 := by
  refine ⟨-⌊a+1/2⌋,?_⟩
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith only [Int.floor_le (a+1/2),Int.lt_floor_add_one (a+1/2)]

theorem travel_sq (x : J → ℝ) (c w : J → ℤ) (h : ∀ i, |x i+(c i:ℝ)| ≤ 1/2) :
    (travel (w-c):ℝ) ≤ 4 * ∑ i, (x i+(w i:ℝ))^2 := by
  rw [travel,Nat.cast_sum,mul_sum]
  exact sum_le_sum fun i _ => round_sq (h i) (w i)

theorem exp_decay (w : J → ℤ) : Real.exp (-(travel w : ℝ)) ≤ decay w := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  rw [show -(travel w : ℝ) = (travel w : ℝ) * -1 by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le he _


end Exciton.Glaze
