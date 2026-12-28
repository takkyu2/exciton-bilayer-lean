module

public import Exciton.VortWind

/-! A lower bound from the mean on each axis, valid for every background. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

variable {A : ι → ℝ} {Λ : ℝ} {b : ι → Point N → ℝ} {q : Faces N}
    {u : Point N → ι → ℝ} {p w : Wind N}

variable {c : ι → ℝ} {v : ι → ℤ}

def broad (N : ι → ℕ) [∀ i, NeZero (N i)] :=
  ∀ i, (N i)^2 ≤ Fintype.card (Point N)

theorem mean_sq (p : Wind N) (i : ι) :
    (∑ x, first p x i)^2 ≤ (Fintype.card (Point N):ℝ) * ‖p‖^2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun x => first p x i)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  rw [← size_sum]
  exact he.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => col_le p x (.inl i)) (by positivity))

theorem origin_sq (h : Coeff A) (hΛ : 0 < Λ) (hb : broad N) (p : Wind N) (i : ι) :
    Λ^2 * (origin A Λ p i)^2 ≤ ‖p‖^2 := by
  have h₁ : (N i:ℝ)^2 ≤ Fintype.card (Point N) := by exact_mod_cast hb i
  have h₂ : 0 < (Fintype.card (Point N):ℝ) := by exact_mod_cast Fintype.card_pos
  have h₃ := zero_lt_one.trans_le (h.lo i)
  have hm := mul_le_mul (mean_sq p i) h₁ (sq_nonneg _) (by positivity)
  have hi := mul_le_mul_of_nonneg_left (one_le_pow₀ (h.lo i) (n:=2))
    (show 0 ≤ (Fintype.card (Point N):ℝ)^2 * ‖p‖^2 by positivity)
  rw [origin]
  field_simp
  nlinarith only [hm,hi]

theorem winding_floor (h : Coeff A) (hΛ : 0 < Λ) (hb : broad N) (p : Wind N) (v : ι → ℤ) :
    Λ^2 * (∑ i, (origin A Λ (whole A N p) i + (v i:ℝ))^2) ≤
      3 * ‖whole A N (p + winding A N Λ v)‖^2 := by
  rw [add_winding,mul_sum]
  simp_rw [← origin_move h hΛ]
  refine le_trans (sum_le_sum fun i _ => origin_sq h hΛ hb _ i) ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.dim) (sq_nonneg _)

end Exciton.Boreas.Vortex
