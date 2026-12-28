module

public import Exciton.RidgeWind
public import Exciton.RidgeFar

/-! The polynomial part changes by a bounded factor near a separated center. -/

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


theorem two_pow_rad (n : ℕ) : (2:ℕ)^n ≤ rad n := Nat.pow_le_pow_left (by decide) _

theorem Band.sides (h : Band o F) (hx : distance o x ≤ 4*rad n) (hy : y ∉ F (n+1)) :
    rad (n+1) ≤ 2*distance x y ∧ distance o x ≤ distance x y ∧
    distance o y ≤ 2 * distance x y := by
  have he : rad (n+1) < distance o y := lt_of_not_ge fun hy' => hy ((h _).1 (mem_ball.mpr hy'))
  rw [rad_succ] at he ⊢
  have := tri o x y
  omega

theorem Band.compare (h : Band o F) (he : gap m ≤ distance o x ∨ gap m ≤ distance o y ∨ m = 0)
    (n : ℕ) : bonus F n x + 1 ≤ exp (11 + rangeD m x y / 128) * (bonus F n y + 1) := by
  have hp := range_nn m x y
  have ha : 2 ≤ exp (11 + rangeD m x y / 128) :=
    (by simpa using two_pow_exp 1 : (2:ℝ) ≤ exp 1).trans
      (exp_le_exp.mpr (by linarith only [hp]))
  induction n with
  | zero => simp only [bonus,zero_add,mul_one]; linarith
  | succ n ih =>
    have hh : bonus F (n+1) x + 1 ≤ 2*(bonus F n x + 1) := by
      rw [bonus]; split <;> linarith
    by_cases hy : y ∈ F n
    · rw [show bonus F (n+1) y = 2*bonus F n y+1 by rw [bonus,ite_eq_left hy]]
      linarith only [ih,hh]
    have ht : 1 ≤ bonus F (n+1) y + 1 := le_add_of_nonneg_left (bonus_nn ..)
    refine le_trans ?_ (le_mul_of_one_le_right (exp_pos _).le ht)
    cases n with
    | zero => exact (bonus_top ..).trans (by simpa using ha)
    | succ n =>
      rcases le_or_gt (distance o x) (4*rad n) with hx|hx
      · obtain ⟨h₁,h₂,h₃⟩ := h.sides hx hy
        have hf : Far m x y := by unfold Far; omega
        have hv : (2:ℝ)^(n+1) ≤ 2 * (distance x y:ℝ) := by
          exact_mod_cast (two_pow_rad _).trans h₁
        have hz : (4:ℝ) ≤ exp 3 :=
          (by have h2 := two_pow_exp 2; norm_num at h2; exact h2 : (4:ℝ) ≤ exp 2).trans (exp_le_exp.mpr (by norm_num))
        refine (bonus_top ..).trans ?_
        rw [pow_succ]
        have hb := mul_le_mul hz hf.density (by positivity) (exp_pos _).le
        rw [← exp_add,show 3 + (8 + rangeD m x y / 128) = 11 + rangeD m x y / 128 by ring] at hb
        linarith only [hv,hb]
      have hz : bonus F (n+1) x = 0 := by
        have he : x ∉ F n := fun hh => hx.not_ge (mem_ball.mp ((h n).2 hh))
        rw [bonus,h.empty hx,ite_eq_right he,mul_zero,add_zero]
      rw [hz] at hh
      linarith only [ha,hh]

end Exciton.Boreas
