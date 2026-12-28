module

public import Exciton.RidgeShell

/-! An exponential envelope with a flat center, pulled back to the contracted lattice. -/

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


def rangeD (n : ℕ) (o x : Point N) : ℝ := distance o x / (rad n:ℝ)

theorem rr_pos (n : ℕ) : (0:ℝ) < rad n := by exact_mod_cast rad_pos n

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem range_nn (n : ℕ) (o x : Point N) : 0 ≤ rangeD n o x := by unfold rangeD; positivity

theorem range_rev (n : ℕ) (o x : Point N) : rangeD n o x = rangeD n x o := by
  rw [rangeD,rangeD,rev]

theorem range_tri (n : ℕ) (o x y : Point N) :
    rangeD n o y ≤ rangeD n o x + rangeD n x y := by
  unfold rangeD
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast tri o x y) (rr_pos _).le

structure Coat (n : ℕ) (o : Point N) (u : Point N → ℝ) : Prop where
  one : ∀ x, distance o x ≤ 4*rad n → u x = 1
  lo : ∀ x, exp (-rangeD n o x) ≤ u x
  hi : ∀ x, u x ≤ exp (12-rangeD n o x)

def tailW (n : ℕ) (o x : Point N) := exp (-max 0 (rangeD n o x - 8))

def coat (n : ℕ) (c : I → Point N) (π₀ : Point N → Point N) (o : Point N) :=
  tailW n o ∘ (merge c n ∘ π₀)

theorem Stamp.coat (h : Stamp S π₀ n Y₀) (c : I → Point N) (o : Point N) :
    Coat n o (Boreas.coat n c π₀ o) := by
  have he (x : Point N) : rangeD n x (merge c n (π₀ x)) ≤ 3 := by
    rw [rangeD,div_le_iff₀ (rr_pos _)]
    exact_mod_cast h.width c x
  constructor
  · intro x hx
    have hv : rangeD n o x ≤ 4 := by rw [rangeD,div_le_iff₀ (rr_pos _)]; exact_mod_cast hx
    have hh := range_tri n o x (merge c n (π₀ x))
    rw [Boreas.coat,Function.comp_apply,Function.comp_apply,tailW,max_eq_left (by
      linarith only [hv,hh,he x]),neg_zero,exp_zero]
  · intro x
    rw [Boreas.coat,Function.comp_apply,Function.comp_apply,tailW,exp_le_exp,neg_le_neg_iff]
    exact max_le (range_nn ..) (by linarith only [range_tri n o x (merge c n (π₀ x)),he x])
  intro x
  let y := merge c n (π₀ x)
  have hr : rangeD n y x ≤ 3 := by rw [range_rev]; exact he x
  rw [Boreas.coat,Function.comp_apply,Function.comp_apply,tailW,exp_le_exp]
  linarith only [range_tri n o y x,hr,le_max_right (0:ℝ) (rangeD n o y-8)]

end Exciton.Boreas
