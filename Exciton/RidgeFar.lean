module

public import Exciton.RidgeCoat

/-! Absorbing powers of the integration radius beyond the separation distance. -/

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


theorem two_pow_exp (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  rw [show exp (n:ℝ) = exp 1 ^ n by rw [← exp_nat_mul,mul_one]]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _

theorem rad_exp (n : ℕ) : (rad n:ℝ) ≤ exp (64*n) := by
  rw [mul_comm (64:ℝ),exp_nat_mul,rad,Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    (le_trans (by norm_num : (↑(1000000000000000000:ℕ):ℝ) ≤ 2^64)
      (by simpa using two_pow_exp 64)) _

theorem gap_scale (n : ℕ) : 10000000000 * (n+1) * rad n ≤ gap n := by
  have he : n+1 ≤ (2:ℕ)^n := Nat.lt_two_pow_self
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)

def Far (n : ℕ) (x y : Point N) := n = 0 ∨ gap n ≤ 4 * distance x y

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Far.absorb (h : Far n x y) : 1000000000 * (n:ℝ) ≤ rangeD n x y := by
  rcases h with rfl|h
  · rw [Nat.cast_zero,mul_zero]; exact range_nn ..
  rw [rangeD,le_div_iff₀ (rr_pos _)]
  have he := (gap_scale _).trans h
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.mul_assoc] at he
  exact_mod_cast (show 1000000000*n*rad n ≤ distance x y by rw [Nat.mul_assoc]; omega)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Far.density (h : Far n x y) :
    (1 + (distance x y:ℝ)) ≤ exp (8 + rangeD n x y / 128) := by
  have hh := rr_pos n
  have ht := range_nn n x y
  have hd : (distance x y:ℝ) = rangeD n x y * rad n := (div_mul_cancel₀ _ hh.ne').symm
  have he : 1+(distance x y:ℝ) ≤ 256 * (rangeD n x y/256 + 1) * exp (64*n) := by
    linarith only [hd,mul_le_mul_of_nonneg_left (rad_exp n) ht,
      one_le_exp_iff.mpr (show 0 ≤ 64*(n:ℝ) by positivity)]
  refine he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul
    (show (256:ℝ) ≤ exp 8 by have h8 := two_pow_exp 8; norm_num at h8; exact h8)
    (add_one_le_exp _) (by positivity) (exp_pos _).le) (exp_pos _).le).trans ?_)
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [ht,h.absorb]

end Exciton.Boreas
