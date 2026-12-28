module

public import Exciton.MicaRoute

/-! Use the generation cutoff to keep the total derivative cost small. -/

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

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



def ration (k : ℕ) : ℝ := if 20 ≤ k then limit k else 0

def payment : ℕ → ℝ
  | 0 => 0
  | k+1 => payment k + 64 * (ration k * headroom)^2

theorem ration_nn (k : ℕ) : 0 ≤ ration k := by
  unfold ration; split
  · exact (limit_pos _).le
  exact le_rfl

theorem ration_le (k : ℕ) : ration k ≤ 1 := by
  unfold ration; split
  · exact limit_small _
  exact zero_le_one

theorem payment_nn (k : ℕ) : 0 ≤ payment k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [payment]; positivity

theorem payment_bound (k : ℕ) : payment k ≤ (1-(1/2:ℝ)^k)/100000000 := by
  induction k with
  | zero => norm_num [payment]
  | succ k ih =>
    rw [payment,ration,pow_succ _ k]
    have ht : 0 ≤ (1/2:ℝ)^k := by positivity
    split
    · next hk =>
        have he : limit k * headroom = (1/2:ℝ)^k /256 := by
          rw [limit,← div_div,mul_comm _ headroom,mul_div_cancel₀ _ headroom_pos.ne']
        rw [he]
        have hh : (1/2:ℝ)^k ≤ 1/1048576 :=
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans (by norm_num)
        linarith only [ih,ht,mul_le_mul_of_nonneg_left hh ht]
    · linarith only [ih,ht]

theorem payment_le (k : ℕ) : payment k ≤ 1/100000000 :=
  (payment_bound k).trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num))

end Exciton.Boreas
