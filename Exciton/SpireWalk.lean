module

public import Exciton.GlideShape

/-! Scaling an increment by an integer using only a uniform second difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {E : Type} [AddCommGroup E] {A : E → ℝ} {v : E} {D : ℝ}

theorem times_bound (hD : 0 ≤ D)
    (h₂ : ∀ t, |A (t+v) + A (t-v) - 2*A t| ≤ D) (t : E) (n : ℕ) :
    |(n:ℝ) * (A (t+v)-A t) - (A (t+n • v) - A t)| ≤ (n:ℝ)^2*D := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have he := h₂ (t+v)
    rw [add_sub_cancel_right] at he
    rw [Nat.cast_succ,add_smul,one_smul,add_comm (n • v),← add_assoc,
      show (n+1:ℝ)*(A (t+v)-A t) - (A (t+v+n • v)-A t) =
        ((n:ℝ)*(A (t+v+v)-A (t+v)) - (A (t+v+n • v)-A (t+v))) -
        (n:ℝ)*(A (t+v+v)+A t-2*A (t+v)) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul,Nat.abs_cast]
    linarith [ih (t+v),mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hD]

theorem increment_scaled (ha : 0 ≤ a) (ha' : a ≤ 1) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ho : ∀ t, |A t| ≤ M) (h₂ : ∀ t, |A (t+v)+A (t-v)-2*A t| ≤ D) (t : E) :
    a*|A (t+v)-A t| ≤ 2*M*a^2 + 2*D := by
  rcases ha.eq_or_lt with he|hp
  · rw [← he]; simp; positivity
  let n := ⌈a⁻¹⌉₊
  have h₁ : 1 ≤ a*(n:ℝ) := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hp).mp (Nat.le_ceil _)
  have h₃ : a*(n:ℝ) ≤ 2 := by
    have hne := Nat.ceil_lt_add_one (inv_nonneg.mpr hp.le)
    have hh := mul_le_mul_of_nonneg_left hne.le hp.le
    rw [mul_add,mul_inv_cancel₀ hp.ne',mul_one] at hh
    linarith
  have hnp : 0 < (n:ℝ) := pos_of_mul_pos_right (by linarith : 0 < a*(n:ℝ)) ha
  have hs : (n:ℝ) * |A (t+v)-A t| ≤ (n:ℝ)^2*D+2*M := by
    have hh := abs_sub_abs_le_abs_sub ((n:ℝ)*(A (t+v)-A t)) (A (t+n • v)-A t)
    rw [abs_mul,Nat.abs_cast] at hh
    linarith [hh,times_bound hD h₂ t n,
      abs_sub (A (t+n • v)) (A t),ho (t+n • v),ho t]
  apply le_of_mul_le_mul_left _ hnp
  rw [mul_left_comm]
  have hh₁ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*M*a by positivity)
  have hh₂ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (n:ℝ)*D by positivity)
  linarith [mul_le_mul_of_nonneg_left hs ha]

end Glide

end Exciton
