module

public import Exciton.GridMatched
public import Exciton.GridSimple

/-! A rectangular period and integer coordinates for its lattice sites. -/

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

def side (s r : ℕ) (i : Axis d) : ℕ :=
  2 * (reach s r).toNat + 1 + if i.val = .y then 1 else 0

instance nzSide (s r : ℕ) (i : Axis d) : NeZero (side s r i) :=
  ⟨by unfold side; omega⟩

theorem extent (s r : ℕ) : 0 ≤ reach s r := by unfold reach hub; positivity
theorem side_int (s r : ℕ) (i : Axis d) : (side s r i:ℤ) =
    2 * reach s r + 1 + if i.val = .y then 1 else 0 := by
  have hh := extent s r
  unfold side
  split <;> omega

omit [NeZero s] [NeZero r] in
theorem side_len (h : Wide s r) (i : Axis d) : 4 ≤ side s r i := by
  have hh := hub_min h
  have ht := side_int s r i
  unfold reach at ht
  split at ht <;> omega

abbrev Cell (d : Bool) (s r : ℕ) := Point (side (d:=d) s r)
abbrev Half (d : Bool) (s r : ℕ) := {p : Spot // Fits d s r p}
abbrev Full (d : Bool) (s r : ℕ) := Bool × Half d s r

def ordinate (b : Bool) (p : Spot) (i : Axis d) : ℤ :=
  if i.val = .y then across b p else coord i.val p

def index (s r : ℕ) (b : Bool) (p : Spot) (i : Axis d) :=
  (reach s r + ordinate b p i).toNat

omit [NeZero s] [NeZero r] in
theorem ordinate_bounds (hp : Fits d s r p) (b : Bool) (i : Axis d) :
    -reach s r ≤ ordinate b p i ∧ ordinate b p i + reach s r < (side s r i:ℤ) := by
  have hh := extent s r
  obtain ⟨i,hi⟩ := i
  rw [side_int]
  cases i <;> cases b <;>
    simp [Fits,abs_eq_max_neg,ordinate,coord,across] at hp ⊢ <;> omega

def pack (c : Full d s r) : Cell d s r := fun i => (index s r c.1 c.2.val i : ZMod (side s r i))

def readAt (y : Cell d s r) (i : Axis d) : ℤ := ((y i).val:ℤ) - reach s r

omit [NeZero s] [NeZero r] in
theorem read_pack (c : Full d s r) (i : Axis d) :
    readAt (pack c) i = ordinate c.1 c.2.val i := by
  obtain ⟨hl,hu⟩ := ordinate_bounds c.2.property c.1 i
  unfold readAt pack index
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

omit [NeZero s] [NeZero r] in
theorem cell_equal {u v : Cell d s r} (he : ∀ i, readAt u i = readAt v i) : u = v := by
  funext i
  apply ZMod.val_injective
  have hh := he i
  unfold readAt at hh
  omega

end Atlas

end Exciton
