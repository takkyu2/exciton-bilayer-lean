module

public import Exciton.RidgeSum

/-! A single inverse-power estimate pays for exponential tails and the center multiplicities. -/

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
theorem gap_large (h : gap n ≤ 4 * distance x y) :
    1000000000 * ((n:ℝ)+1) ≤ rangeD n x y := by
  rw [rangeD,le_div_iff₀ (rr_pos _)]
  have he := (gap_scale _).trans h
  rw [Nat.mul_assoc] at he
  exact_mod_cast (show 1000000000*(n+1)*rad n ≤ distance x y by rw [Nat.mul_assoc]; omega)

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem decay_tail (h : gap n ≤ 4 * distance x y) :
    exp (128 + 4*(n:ℝ) - rangeD n x y/2) ≤ decay (distance x y)/32 := by
  have hx := gap_large h
  have h₁ : (32:ℝ) ≤ exp 5 := by have hh := two_pow_exp 5; norm_num at hh; exact hh
  have h₂ := pow_le_pow_left₀ (show 0 ≤ (1:ℝ)+distance x y by positivity)
    (Far.density (n:=n) (x:=x) (y:=y) (Or.inr h)) 5
  rw [← exp_nat_mul] at h₂
  rw [decay,le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le) h₂
    (by positivity) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_one_iff]
  norm_num
  linarith only [hx,Nat.cast_nonneg (α:=ℝ) n]

def rate (n : ℕ) (x y : Point N) := exp (26+2*n-rangeD n x y)

theorem rate_cross (hx : Coat n x u) (hy : Coat n y v)
    (hf : Band x F) (hg : Band y G) (z : Point N) :
    4 * (focus u F n z * focus v G n z) ≤ rate n x y := by
  have h₁ : (4:ℝ) ≤ exp 2 := by have hh := two_pow_exp 2; norm_num at hh; exact hh
  refine (mul_le_mul h₁ (mul_le_mul (hx.den hf z) (hy.den hg z)
    (focus_pos hy.pos G n z).le (exp_pos _).le)
    (mul_nonneg (focus_pos hx.pos F n z).le (focus_pos hy.pos G n z).le) (exp_pos _).le).trans ?_
  rw [rate,← exp_add,← exp_add,exp_le_exp,range_rev n y z]
  linarith only [range_tri n x z y]

end Exciton.Boreas
