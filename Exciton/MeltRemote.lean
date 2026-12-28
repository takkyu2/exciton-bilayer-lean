module

public import Exciton.MeltTail
public import Exciton.ShelfTotal

/-! On a square or cubic torus the wrapping error is below the square of the chosen step. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glide Knots
variable {k : ℕ}

theorem wrap_threshold :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l → ∀ M : ℝ, 0 < M → M ≤ (l:ℝ)^3 →
      ∃ k : ℕ, 6*k+13 ≤ l ∧ 8*M^2*fade k ≤ (tinyStep M)^2/10^25 := by
  obtain ⟨L,_,h⟩ := poly_exp (c:=16*10^25) (by norm_num : (0:ℝ)<1/24) 126
  obtain ⟨n,hn⟩ := exists_nat_gt L
  refine ⟨max 30 n,fun l hl M hm hu => ?_⟩
  let k := l / 12
  have hh : 6*k+13 ≤ l := by unfold k; omega
  have hk : (l:ℝ) ≤ 24*(k:ℝ) := by exact_mod_cast (show l ≤ 24*k by unfold k; omega)
  have hs : L ≤ (l:ℝ) := hn.le.trans (by exact_mod_cast (max_le_iff.mp hl).2)
  have he : 16*10^25*M^42 ≤ (16:ℝ)^k := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le hu 42)
      (by norm_num : (0:ℝ) ≤ 16*10^25)) ?_
    rw [← pow_mul]
    refine (h _ hs).trans ((exp_le_exp.mpr (show (1:ℝ)/24*l ≤ (k:ℝ)*1 by linarith)).trans ?_)
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  refine ⟨k,hh,?_⟩
  rw [tinyStep,fade,one_div,inv_pow]
  field_simp
  linarith only [he]

theorem cube_upper (hd : Fintype.card ι ≤ 3) (k : ℕ) [NeZero k]
    (he : ∀ i, N i = k) :
    (Fintype.card (Point N):ℝ) ≤ (k:ℝ)^3 := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr (NeZero.pos k)
  simp only [card_point,he,prod_const,card_univ,Nat.cast_pow]
  exact pow_le_pow_right₀ hk hd

end Exciton.Boreas.Vortex
