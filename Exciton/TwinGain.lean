module

public import Exciton.TwinVolume

/-! Scales for the charged blocks and their upper weighted bound. -/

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



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

def gain (m n : ℕ) := √((2:ℝ)^m)/√((2:ℝ)^n)

theorem gain_pos (m n : ℕ) : 0 < gain m n := by unfold gain; positivity

theorem gain_sq (m n : ℕ) : gain m n ^2 = (2:ℝ)^m/2^n := by
  rw [gain,div_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]

@[simp] theorem gain_self (n : ℕ) : gain n n = 1 :=
  div_self (by positivity)

theorem gain_inc (m n : ℕ) : 7*gain m n ≤ 5*gain (m+1) n := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (gain_pos ..).le)
  rw [mul_pow,mul_pow,gain_sq,gain_sq,pow_succ (2:ℝ) m,← mul_div_assoc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith only [show (0:ℝ) ≤ 2^m by positivity])
    (by positivity)

theorem Rings.upper (h : Rings S x y F G) (hm : m ≤ n) (ha : rad m ≤ N a)
    (hc : Coeff A) (hv : Calm A T p) (ht : m = 0 ∨ Blocks (twins x y) (rad m) ⊆ T) :
    gain m n * ‖weight (twinWeight F G n) p‖ ≤ 8*‖p‖ := by
  have h₀ : extra (both F G) m p ≤ 2 * ‖p‖^2 := by
    rcases ht with rfl|ht
    · rw [extra_zero]; positivity
    rw [blocks_twins,union_subset_iff] at ht
    linarith only [extra_both F G m p,((h.left.nest ha ht.1).bound hc hv).trans (part_le ..),
      ((h.right.nest ha ht.2).bound hc hv).trans (part_le ..)]
  have h₁ : (2:ℝ)^m*(‖p‖^2 + extra (both F G) n p) ≤ 8^2*‖p‖^2*2^n := by
    induction n,hm using Nat.le_induction with
    | base =>
      linarith only [mul_le_mul_of_nonneg_left h₀ (by positivity : (0:ℝ) ≤ 2^m),
        show 0 ≤ (2:ℝ)^m*‖p‖^2 by positivity]
    | succ n _ ih =>
      rw [extra_succ,pow_succ (2:ℝ) n]
      linarith only [ih,mul_le_mul_of_nonneg_left (part_le (both F G n) p)
        (show (0:ℝ) ≤ 2^m by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,gain_sq,twin_norm,div_mul_eq_mul_div]
  exact (div_le_iff₀ (by positivity)).mpr h₁

end Exciton.Boreas
