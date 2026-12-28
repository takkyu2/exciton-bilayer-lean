module

public import Exciton.BorealWeight

/-! Additive square weights on a finite stack of nested sets. -/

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


def bonus (F : ℕ → Finset (Point N)) : ℕ → Point N → ℝ
  | 0, _ => 0
  | n+1, x => 2 * bonus F n x + if x ∈ F n then 1 else 0

def extra (F : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) :=
  ∑ x, bonus F n x * sizeAt p x

theorem extra_zero (F : ℕ → Finset (Point N)) (p : Wind N) : extra F 0 p = 0 :=
  sum_eq_zero fun _ _ => zero_mul _

theorem extra_succ (F : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) :
    extra F (n+1) p = 2 * extra F n p + part (F n) p := by
  simp only [extra,bonus,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ite_mul,one_mul,
    zero_mul,part]
  simp

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem bonus_nn (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) : 0 ≤ bonus F n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [bonus]; split <;> positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem bonus_top (F : ℕ → Finset (Point N)) (n : ℕ) (x : Point N) : bonus F n x + 1 ≤ 2^n := by
  induction n with
  | zero => simp [bonus]
  | succ n ih => rw [bonus,pow_succ]; split <;> linarith

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem bonus_min (h : m < n) (hx : x ∈ F m) : (2:ℝ)^(n-(m+1)) ≤ bonus F n x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bonus]
    rcases (Nat.le_of_lt_succ h).eq_or_lt with he|he
    · rw [show n = m by omega,ite_eq_left hx,Nat.sub_self,pow_zero]
      linarith only [bonus_nn F m x]
    rw [show n+1-(m+1) = n-(m+1)+1 by omega,pow_succ]
    split <;> linarith only [ih (by omega)]

theorem extra_nn (F : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) : 0 ≤ extra F n p :=
  sum_nonneg fun _ _ => mul_nonneg (bonus_nn ..) (size_nn ..)

end Exciton.Boreas
