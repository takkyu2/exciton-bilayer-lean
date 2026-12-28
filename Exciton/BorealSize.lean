module

public import Exciton.BorealCut

/-! An explicit local square and difference bound for harmonic components. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


structure Coeff (A : ι → ℝ) : Prop where
  dim : Fintype.card ι ≤ 3
  lo : ∀ i, 1 ≤ A i
  hi : ∀ i, A i ≤ 10000

omit [DecidableEq ι] in
theorem Coeff.total (q : Coeff A) : ∑ i, (A i)^2 ≤ 300000000 := by
  refine (sum_le_card_nsmul _ _ (10000^2:ℝ) (fun i _ =>
    pow_le_pow_left₀ (zero_le_one.trans (q.lo i)) (q.hi i) 2)).trans ?_
  rw [nsmul_eq_mul,card_univ]
  linarith only [show (Fintype.card ι:ℝ) ≤ 3 by exact_mod_cast q.dim]

theorem Harm.diff (q : Harm A o r u) (hc : Coeff A) (i : ι) :
    ∑ x, (fd (localize o r u) i x)^2 ≤ 300000000 * mass o r u := by
  have he : energy A (localize o r u) ≤ 300000000 * mass o r u := by
    unfold localize
    rw [q.local_energy (fun x hx => tent_zero hx)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc.total (mass_nn o r u))
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (tent_cost ..) (sq_nonneg _)
  refine le_trans ?_ he
  unfold energy
  refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun x _ => sq_nonneg _)) (mem_univ i))
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (hc.lo i))

theorem localized_le (o : Point N) (r : ℕ) (u : Point N → ℝ) :
    ∑ x, (localize o r u x)^2 ≤ (r:ℝ)^2 * mass o r u := by
  rw [mass,ball,sum_filter,mul_sum]
  apply sum_le_sum
  intro x _
  unfold localize
  split
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le ..)) _) (sq_nonneg _)
  next hx => simp [tent_zero (le_of_not_ge hx)]

end Exciton.Boreas
