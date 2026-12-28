module

public import Exciton.TwinFinish

/-! The number of charged blocks is bounded by a logarithm of separation. -/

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

omit [DecidableEq ι] in
theorem distance_sum (x y : Point N) : distance x y ≤ ∑ i, N i :=
  sum_le_sum fun _ _ => (min_le_left _ _).trans (ZMod.val_lt _).le

theorem rank_exists (r : ℕ) : ∃ n, r ≤ 3*rad (n+1) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt r (by decide : 1 < (1000000000000000000:ℕ))
  change r < rad n at hn
  exact ⟨n,by have : rad n ≤ rad (n+1) := rad_mono (Nat.le_succ n); omega⟩

def scaleRank (r : ℕ) := Nat.find (rank_exists r)

theorem rank_upper (r : ℕ) : r ≤ 3*rad (scaleRank r + 1) := Nat.find_spec (rank_exists r)

theorem rank_mono : Monotone scaleRank := fun r s h =>
  Nat.find_min' (rank_exists r) (h.trans (rank_upper s))

theorem rank_lower (hr : 0 < scaleRank r) : 3*rad (scaleRank r) < r := by
  have h := Nat.find_min (rank_exists r) (show scaleRank r - 1 < scaleRank r by omega)
  rwa [Nat.sub_add_cancel hr,not_le] at h

theorem rank_bound (r : ℕ) : 2^scaleRank r ≤ 1 + r := by
  have hh : 2^scaleRank r ≤ rad (scaleRank r) :=
    Nat.pow_le_pow_left (by decide : 2 ≤ 1000000000000000000) _
  rcases Nat.eq_zero_or_pos (scaleRank r) with h|h
  · simp [h]
  have := rank_lower h
  omega

omit [DecidableEq ι] in
theorem rank_fits (hw : Vortex.regular N) (hr : r ≤ ∑ i, N i) (i : ι) :
    rad (scaleRank r) ≤ N i := by
  rcases Nat.eq_zero_or_pos (scaleRank r) with h|h
  · rw [h,rad_zero]; exact NeZero.pos (N i)
  have := rank_lower h
  have := hw i
  omega

theorem rank_gap (h : gap m ≤ r) : m ≤ scaleRank r := by
  have hh := rank_upper r
  have hp := gap_big m
  have := rad_pos m
  by_contra! hn
  have := rad_mono (show scaleRank r+1 ≤ m by omega)
  omega

end Exciton.Boreas
