module

public import Exciton.GridLookup

/-! Each unit pair has a unique direction and positive orientation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

def level (c : Full d s r) (j : Dir) : ℤ :=
  if j = .y then across c.1 c.2.val else coord j c.2.val

def road (c c' : Full d s r) (i : Dir) :=
  ∀ j, level c' j = level c j + if j = i then 1 else 0

omit [NeZero s] [NeZero r] in
theorem road_lit {j₀' : Dir} (he : road c c' j₀') : Allowed d j₀' := by
  unfold Allowed
  by_contra! hn
  have hd : d=false := by simpa using hn.2
  obtain ⟨rfl,_⟩ := hn
  have hh := he .z
  simp [level,coord,c.2.property.2.2.2.2 hd,c'.2.property.2.2.2.2 hd] at hh

omit [NeZero s] [NeZero r] in
theorem road_unique {i j : Dir} (he : road c c' i) (hf : road c c' j) : i=j := by
  have hh := he i
  have hl := hf i
  by_contra hn
  simp [hn] at hh hl
  omega

omit [NeZero s] [NeZero r] in
theorem road_order {i j : Dir} (he : road c c' i) (hf : road c' c j) : False := by
  have hh := he i
  have hl := hf i
  simp at hh
  split at hl <;> omega

def blockDist (c c' : Full d s r) := span c.1 c.2.val c'.1 c'.2.val

omit [NeZero s] [NeZero r] in
theorem block_dist (c c' : Full d s r) :
    blockDist c c' = |level c .x - level c' .x| + |level c .y - level c' .y| +
      |level c .z - level c' .z| := rfl

omit [NeZero s] [NeZero r] in
theorem road_unit {i : Dir} (he : road c c' i) : blockDist c c' = 1 := by
  rw [block_dist,he .x,he .y,he .z]
  cases i <;> simp [abs_eq_max_neg]

omit [NeZero s] [NeZero r] in
theorem unit_road (he : blockDist c c' = 1) :
    ∃ i : Axis d, road c c' i.val ∨ road c' c i.val := by
  suffices ∃ i, road c c' i ∨ road c' c i by
    obtain ⟨i,hi⟩ := this
    exact ⟨⟨i,hi.elim road_lit road_lit⟩,hi⟩
  rw [block_dist] at he
  simp only [abs_eq_max_neg] at he
  have ht : level c .x + 1 = level c' .x ∨ level c' .x + 1 = level c .x ∨
      level c .y + 1 = level c' .y ∨ level c' .y + 1 = level c .y ∨
      level c .z + 1 = level c' .z ∨ level c' .z + 1 = level c .z := by omega
  rcases ht with ht|ht|ht|ht|ht|ht
  · use Dir.x; left; intro j; cases j <;> simp <;> omega
  · use Dir.x; right; intro j; cases j <;> simp <;> omega
  · use Dir.y; left; intro j; cases j <;> simp <;> omega
  · use Dir.y; right; intro j; cases j <;> simp <;> omega
  · use Dir.z; left; intro j; cases j <;> simp <;> omega
  use Dir.z; right; intro j; cases j <;> simp <;> omega

end Atlas

end Exciton
