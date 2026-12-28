module

public import Exciton.TrayArray

/-! The tower width squared fits in one cell in both dimensions. -/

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
theorem side_low (h : Wide s r) (i : Axis d) :
    count (Arm d) r ≤ side s r i := by
  have hd := arm_le (dim_le d)
  have hx := Nat.mul_le_mul_right (2*r) hd
  have hm : 8*r ≤ s*r := Nat.mul_le_mul_right _ h.1
  have he := side_int s r i
  unfold reach hub len at he
  rw [mul_assoc 4 s r] at he
  unfold count Arm
  split at he <;> omega

theorem side_high (s r : ℕ) (i : Axis d) :
    side s r i ≤ 8*r*(2*s)+2 := by
  have he := side_int s r i
  rw [show 8*r*(2*s)+2=4*(4*s*r)+2 by ring]
  unfold reach hub len at he
  split at he <;> omega

omit [NeZero s] [NeZero r] in
theorem tower_fits (h : Wide s r) (d : Bool) :
    count (Arm d) r ^ 2 ≤ Fintype.card (Cell d s r) := by
  rw [card_point]
  have hp : 1 ≤ count (Arm d) r := Nat.le_add_left _ _
  calc
    _ ≤ count (Arm d) r ^ Fintype.card (Axis d) :=
        Nat.pow_le_pow_right hp (by rw [dimension]; split <;> decide)
    _ = ∏ _ : Axis d, count (Arm d) r := by simp
    _ ≤ _ := prod_le_prod (fun i _ => side_low h i)

theorem cell_cap (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :
    Fintype.card (Cell d s r) ≤ (8*r*(2*s)+2) ^ Fintype.card (Axis d) := by
  rw [card_point,← card_univ,← prod_const]
  exact prod_le_prod fun i _ => side_high _ _ _

theorem lone_le (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] :
    Fintype.card (Lone d s r) ≤ Fintype.card (Cell d s r) :=
  Fintype.card_le_of_injective (fun l : Lone d s r => pack l.val)
    (fun _ _ he => Subtype.ext (pack_injective he))

end Atlas

end Exciton
