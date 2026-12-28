module

public import Exciton.TrayVolume
public import Exciton.TrayFull

/-! A fixed spacing gives the required singleton density at every arm length. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

open Reservoir
variable {l' : Lone d s r} {ω : ℝ}

omit [NeZero s] [NeZero r] in
theorem filled_axis (h : Wide s r) (hw : 0 < ω) (hs : 32 ≤ ω*s) :
    (1-ω/3) * (8*r*(2*(s:ℝ))+2) ≤ 8*(r:ℝ)*(2*s-16) := by
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.2
  have hh := mul_le_mul_of_nonneg_right hs (show (0:ℝ) ≤ r by positivity)
  linarith

theorem filled_cell (h : Wide s r) (hw : 0 < ω) (ho : ω ≤ 1/2) (hs : 32 ≤ ω*s) (d : Bool) :
    (1-ω)*Fintype.card (Cell d s r) ≤ (Fintype.card (Lone d s r):ℝ) := by
  have hd : 1-ω ≤ (1-ω/3)^Fintype.card (Axis d) := by
    rw [dimension]
    split
    · have hh : 0 ≤ ω^2*(9-ω) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    nlinarith [sq_nonneg ω]
  have he : (Fintype.card (Cell d s r):ℝ) ≤
      (8*(r:ℝ)*(2*s)+2)^Fintype.card (Axis d) := by exact_mod_cast cell_cap d s r
  have hx : (8*(r:ℝ)*(2*s-16))^Fintype.card (Axis d) ≤
      (Fintype.card (Lone d s r):ℝ) := by
    have hh := (Nat.cast_le (α:=ℝ)).mpr (many_lone d s r)
    push_cast [Nat.cast_sub (show 16 ≤ 2*s by have := h.1; omega)] at hh
    exact hh
  calc
    _ ≤ (1-ω/3)^Fintype.card (Axis d)*(8*(r:ℝ)*(2*s)+2)^Fintype.card (Axis d) :=
      mul_le_mul hd he (by positivity) (by linarith)
    _ ≤ _ := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity))
        (filled_axis h hw hs) _).trans hx

theorem geometry (h : Wide s r) (hw : 0 < ω) (ho : ω ≤ 1/2) (hs : 32 ≤ ω*s) (d : Bool) :
    Geometry (Bin (d:=d) (s:=s) (r:=r)) Short (count (Arm d) r)
      (Fintype.card (Cell d s r)) ω 1 ((2*s:ℝ)^3) := by
  refine ⟨?_,hw,ho,?_,?_,small_short,?_,?_,?_⟩
  · exact_mod_cast (Fintype.card_pos (α:=Cell d s r))
  · rw [entire_population]
    exact filled_cell h hw ho hs d
  · rw [entire_population]
    exact_mod_cast lone_le d s r
  · intro i
    unfold sizes
    exact_mod_cast small_bin i
  · have hh : (1:ℝ) ≤ 2*s := by exact_mod_cast (show 1 ≤ 2*s by have := h.1; omega)
    exact one_le_pow₀ hh
  rw [one_mul]
  exact_mod_cast tower_fits h d

end Atlas

end Exciton
