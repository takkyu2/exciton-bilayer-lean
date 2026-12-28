module

public import Exciton.CoveRadius

/-! The weighted cost of a shift is charged to its own generation. -/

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

variable {d₀ : I → ℕ} {f₀ : I → T₀ → ℝ}

def extraSteps (m : ℕ) := 6*(m+1)

theorem room_steps (m n : ℕ) :
    5*(8*gain (2*m) n * 2^m) ≤ 10*gain 0 n*(7/5)^extraSteps m := by
  have hu : (2:ℝ)^m * 2^m * 4 ≤ (7/5:ℝ)^extraSteps m := by
    rw [extraSteps,pow_mul,← pow_add,← two_mul,pow_mul]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^2)
      (by norm_num : (2:ℝ)^2 ≤ (7/5)^6) (m+1)
    rw [pow_succ ((2:ℝ)^2) m] at he
    norm_num at he ⊢
    exact he
  rw [gain_double]
  linarith only [mul_le_mul_of_nonneg_left hu (gain_pos 0 n).le]

theorem step_price (k : ℕ) : 2*upkeep^extraSteps (clock k) ≤ exp ((k:ℝ)+2) := by
  have ht : upkeep ≤ exp (1/1000000000) := by rw [upkeep,add_comm]; exact add_one_le_exp _
  have hq := mul_le_mul (by simpa using two_pow_exp 1 : (2:ℝ) ≤ exp 1)
    (pow_le_pow_left₀ upkeep_pos.le ht (extraSteps (clock k))) (pow_pos upkeep_pos _).le
    (exp_pos _).le
  refine hq.trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp,extraSteps,clock]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

theorem Rings.near_dual (hr : Rings S x y F G) (hc : Coeff A) (ha : rad n ≤ N a)
    (hp : Light o m α p) (hα : α ≤ 1) (ho : distance o x < gap m ∨ distance o y < gap m) :
    DualBound (weight (twinWeight F G n)) (whole A N p) (10*gain 0 n*(7/5)^extraSteps m) := by
  obtain ⟨l,h,_⟩ := (sheet_nil (starG (N:=N) A)).grow (subset_univ _)
  have hh : Round S univ (twins x y) := ⟨subset_univ _,fun _ => Or.inl (subset_univ _)⟩
  have he := hr.dual_cap ha hc hh h p
  rw [cap_whole h] at he
  have ht := twin_lower (n:=n) (Or.inr (hp.near_trim ho hr))
  have hu := he.trans (mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left (hp.near_size hα)
      (mul_nonneg (by norm_num) (gain_pos ..).le))) (by norm_num))
  intro v
  have hi (z) : ((twinWeight F G n)⁻¹) z * twinWeight F G n z = 1 :=
    inv_mul_cancel₀ (twin_pos _ _ _ _).ne'
  rw [← weight_dual hi (whole A N p) v]
  exact (dot_abs ..).trans (mul_le_mul_of_nonneg_right (hu.trans (room_steps m n))
    (norm_nonneg _))

end Exciton.Boreas
