module

public import Exciton.RidgeCover

/-! Paying for a compact input by the difference between its support scale and its sweep scale. -/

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

variable {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}


def Held (o : Point N) (r : ℕ) (p : Wind N) :=
  ∀ x, r < distance o x → ∀ k, col p k x = 0

def Light (o : Point N) (n : ℕ) (α : ℝ) (p : Wind N) :=
  ∃ m k : ℕ, m+1+2*k ≤ n ∧ Held o (rad m) p ∧ 5 * ‖p‖ ≤ α * 2^k

theorem steep (hp : ∀ x, 0 < u x) (hg : Band o F) (hs : m+1+2*h ≤ n)
    (hx : x ∈ ball o (rad m)) : (2:ℝ)^h * escape u F n x ≤ 1 := by
  rw [escape,← div_eq_mul_inv,div_le_one (focus_pos hp _ _ x)]
  apply le_of_sq_le_sq _ (focus_pos hp _ _ x).le
  rw [focus_sq,← pow_mul,Nat.mul_comm h]
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 2*h ≤ n-(m+1))).trans
    (bonus_min (by omega) ((hg m).1 hx))

theorem cheap (hp : ∀ x, 0 < u x) (hg : Band o F) (hs : m+1+2*h ≤ n)
    (hk : Held o (rad m) p) : (2:ℝ)^h * ‖weight (escape u F n) p‖ ≤ ‖p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,norm_weight,mul_sum,← size_sum p]
  apply sum_le_sum
  intro x _
  rcases le_or_gt (distance o x) (rad m) with hx|hx
  · rw [← mul_assoc,← mul_pow]
    have h₁ := focus_pos hp F n x
    exact mul_le_of_le_one_left (size_nn ..)
      (pow_le_one₀ (by unfold escape; positivity) (steep hp hg hs (mem_ball.mpr hx)))
  have he : sizeAt p x = 0 := sum_eq_zero fun k _ => by rw [hk x hx,zero_pow (by decide : 2 ≠ 0)]
  rw [he,mul_zero,mul_zero]

theorem Light.fee (hl : Light o n α p) (hp : ∀ x, 0 < u x) (hg : Band o F) :
    5 * ‖weight (escape u F n) p‖ ≤ α := by
  obtain ⟨m,k,hs,hk,he⟩ := hl
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k by positivity)
  linarith only [he,cheap hp hg hs hk]

end Exciton.Boreas
