module

public import Exciton.CragPass

/-! A summable choice of cost per generation. -/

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


def clock (k : ℕ) := 128 * (k+1)

theorem clock_strict : StrictMono clock := fun i j h => by unfold clock; omega

theorem clock_pos (k : ℕ) : 0 < clock k := by unfold clock; omega

def limit (k : ℕ) : ℝ := (1/2:ℝ)^k / (256*headroom)

def toll : ℕ → ℝ
  | 0 => 0
  | k+1 => toll k + 32 * (limit k * headroom)^2

theorem limit_pos (k : ℕ) : 0 < limit k := by unfold limit headroom; positivity

theorem limit_small (k : ℕ) : limit k ≤ 1 := by
  have he : 1 ≤ headroom := Real.one_le_exp_iff.mpr (by norm_num)
  rw [limit,div_le_one (by linarith)]
  exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith)

theorem toll_nn (k : ℕ) : 0 ≤ toll k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [toll]; positivity

theorem toll_bound (k : ℕ) : toll k ≤ (1 - (1/2:ℝ)^k)/512 := by
  induction k with
  | zero => norm_num [toll]
  | succ k ih =>
    have he : limit k * headroom = (1/2:ℝ)^k /256 := by
      rw [limit,← div_div,mul_comm _ headroom,mul_div_cancel₀ _ headroom_pos.ne']
    have hh : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have ht : 0 ≤ (1/2:ℝ)^k := by positivity
    rw [toll,he,pow_succ _ k]
    linarith only [ih,ht,mul_le_mul_of_nonneg_left hh ht]

theorem toll_le (k : ℕ) : toll k ≤ 1/512 :=
  (toll_bound k).trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num))

end Exciton.Boreas
