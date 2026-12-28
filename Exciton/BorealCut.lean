module

public import Exciton.BorealLap

/-! A cutoff with unit slope and the interior Dirichlet bound, uniform in the side lengths. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


def tent (o : Point N) (r : ℕ) (x : Point N) : ℝ := ↑(r-distance o x)

def keep (o : Point N) (r : ℕ) (u : Point N → ℝ) (x : Point N) :=
  if distance o x ≤ r then u x else 0

def localize (o : Point N) (r : ℕ) (u : Point N → ℝ) (x : Point N) :=
  tent o r x * u x

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem tent_zero (hx : r ≤ distance o x) : tent o r x = 0 := by
  rw [tent,Nat.sub_eq_zero_of_le hx,Nat.cast_zero]

theorem tent_slope (o : Point N) (r : ℕ) (i : ι) (x : Point N) :
    (fd (tent o r) i x)^2 ≤ 1 := by
  have h := along o x i
  have he : |fd (tent o r) i x| ≤ 1 := by
    rw [fd,abs_sub_le_iff]
    simp only [sub_le_iff_le_add]
    unfold tent
    constructor <;> norm_cast <;> omega
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) he

theorem keep_total (o : Point N) (r : ℕ) (u : Point N → ℝ) :
    ∑ x, (keep o r u x)^2 = mass o r u := by
  simp only [mass,ball,sum_filter,keep,ite_pow,zero_pow (by decide : 2 ≠ 0)]

theorem tent_cost (o : Point N) (r : ℕ) (u : Point N → ℝ) (i : ι) :
    ∑ x, (fd (tent o r) i x)^2 * u x * u (x+Torus.unit N i) ≤ mass o r u := by
  let a (x : Point N) := (keep o r u x)^2
  have he : ∑ x, (a x + a (x+Torus.unit N i))/2 = mass o r u := by
    rw [← sum_div,sum_add_distrib,sum_move i a]
    unfold a
    rw [keep_total,add_self_div_two]
  rw [← he]
  apply sum_le_sum
  intro x _
  have h := along o x i
  by_cases hx : distance o x ≤ r ∧ distance o (x+Torus.unit N i) ≤ r
  · simp only [a,keep,ite_eq_left hx.1,ite_eq_left hx.2]
    generalize hδ : fd (tent o r) i x = t
    have ht := tent_slope o r i x
    rw [hδ] at ht
    linarith only [mul_le_mul_of_nonneg_left
      (show u x * u (x+Torus.unit N i) ≤ ((u x)^2+(u (x+Torus.unit N i))^2)/2 by
        linarith only [sq_nonneg (u x-u (x+Torus.unit N i))]) (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht (show 0 ≤ (u x)^2+(u (x+Torus.unit N i))^2 by positivity)]
  rw [fd,tent_zero (show r ≤ distance o (x+Torus.unit N i) by omega),
    tent_zero (show r ≤ distance o x by omega),sub_zero,zero_pow (by decide : 2 ≠ 0),
    zero_mul,zero_mul]
  unfold a
  positivity

end Exciton.Boreas
