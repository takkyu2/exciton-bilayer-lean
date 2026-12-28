module

public import Exciton.VortNeighbours

/-! Accounting for the last true merge. Brief isolation costs no annular energy. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


def scale (n : ℕ) := 16^n
def age (n t : ℕ) := n + (3*t - 2*n)
def tariff (B n : ℕ) : ℝ := (min B n : ℕ) + (1 - 1/((n:ℝ)+1))
def lightMass (n m : ℕ) := m < (n+1)*(n+2)
def due (B n t m : ℕ) := B ≤ n ∧ 3*t ≤ 2*n+1 ∧ lightMass n m

theorem scale_succ (n : ℕ) : scale (n+1) = 16 * scale n := pow_succ' ..
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity
theorem scale_le (h : t ≤ n) : scale t ≤ scale n := Nat.pow_le_pow_right (by decide) h

theorem age_join (n t s : ℕ) : age n n ≤ age n t + age n s := by
  unfold age
  omega

theorem tariff_top (B n : ℕ) : tariff B n ≤ B+1 := by
  unfold tariff
  have hh : (↑(min B n) : ℝ) ≤ B := Nat.cast_le.mpr (min_le_left _ _)
  linarith only [hh,show 0 ≤ 1/((n:ℝ)+1) by positivity]

theorem tariff_step (B n : ℕ) :
    tariff B (n+1) = tariff B n + (if n < B then 1 else 0) +
      1 / ((n+1:ℝ)*(n+2)) := by
  have hh : (↑(min B (n+1)):ℝ) = ↑(min B n) + (if n < B then 1 else 0) := by
    split
    · exact_mod_cast (show min B (n+1) = min B n + 1 by omega)
    · rw [add_zero]; exact_mod_cast (show min B (n+1) = min B n by omega)
  unfold tariff
  rw [hh,Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring]
  field_simp
  ring

theorem tariff_mono (B n : ℕ) : tariff B n ≤ tariff B (n+1) := by
  rw [tariff_step]
  exact le_trans (le_add_of_nonneg_right (by split <;> norm_num)) (le_add_of_nonneg_right (by positivity))

theorem tariff_pay {B : ℕ} (hm : 1 ≤ m) (h : n < B ∨ ¬ lightMass n m) :
    1 ≤ (m:ℝ)*(tariff B (n+1)-tariff B n) := by
  rw [tariff_step,show ∀ a b c : ℝ, a + b + c - a = b+c by intros; ring]
  split
  · have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact one_le_mul_of_one_le_of_one_le hp (le_add_of_nonneg_right (by positivity))
  next hq =>
    rw [zero_add,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast le_of_not_gt (h.resolve_left hq)

theorem clock_pay {B : ℕ} (hm : 1 ≤ m) (h : ¬ due B n t m) :
    (age (n+1) t : ℝ) + 1 ≤ age n t + 2*m*(tariff B (n+1)-tariff B n) := by
  by_cases hy : 2*n+2 ≤ 3*t
  · have he : (age (n+1) t:ℝ) + 1 ≤ age n t := by
      exact_mod_cast (show age (n+1) t + 1 ≤ age n t by unfold age; omega)
    exact he.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sub_nonneg.mpr (tariff_mono B n))))
  have he : (age (n+1) t:ℝ) ≤ age n t + 1 := by
    exact_mod_cast (show age (n+1) t ≤ age n t + 1 by unfold age; omega)
  have ht := tariff_pay (B:=B) (n:=n) hm (by
    by_cases hb : n < B
    · exact Or.inl hb
    exact Or.inr fun hl => h ⟨by omega,by omega,hl⟩)
  linarith only [ht,he]

end Exciton.Boreas.Vortex
