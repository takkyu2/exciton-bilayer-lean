module

public import Exciton.ThermalContact

/-! A unitary change of the order of the one-species modes and its two-layer lift. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

abbrev Joined (X Y : Type) := Finset X × Finset Y
abbrev Major (X Y : Type) := Matrix (Joined X Y) (Finset (X ⊕ Y)) ℂ

def orders (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (i : X ⊕ Y) (b : Bool) :=
  if b then fields X Y i else (fields X Y i)ᴴ

theorem orders_car (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    Orbital.Canonical (orders X Y) := by
  have h := fields_car X Y
  constructor
  · intro x b; cases b <;> simp [orders]
  intro x y b d
  cases b <;> cases d <;> simp only [orders,Bool.false_eq_true,ite_false,ite_true,
    ne_eq,not_true_eq_false,and_false,Bool.true_eq_false,not_false_eq_true,and_true]
  · have he := congrArg Matrix.conjTranspose (h.odd y x)
    rwa [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,conjTranspose_zero] at he
  · exact h.pair x y
  · rw [add_comm]
    simpa only [eq_comm (a:=y) (b:=x)] using h.pair y x
  exact h.odd x y

structure Reorder (M : Major X Y) : Prop where
  iso : Mᴴ * M = 1
  onto : M * Mᴴ = 1
  up : ∀ i, Through M (fields X Y i) (bit i true)
  down : ∀ i, Through M (fields X Y i)ᴴ (bit i false)

theorem reorder_exists (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    ∃ M : Major X Y, Reorder M := by
  obtain ⟨V,hv,ht,h⟩ := (orders_car X Y).unitary (by
    simp [Fintype.card_finset,Fintype.card_sum,pow_add])
  exact ⟨V,hv,ht,fun i => h i true,fun i => h i false⟩

variable {M : Major X Y}

def twoLayer (M : Major X Y) := channel M M

theorem Reorder.double (h : Reorder M) : (twoLayer M)ᴴ * twoLayer M = 1 :=
  channel_orth h.iso h.iso

theorem Reorder.both (h : Reorder M) : twoLayer M * (twoLayer M)ᴴ = 1 := by
  rw [twoLayer,channel_adjoint,channel_mul,h.onto,channel_one]

theorem Reorder.hop (h : Reorder M) (x y : X ⊕ Y) :
    Through M (fields X Y x * (fields X Y y)ᴴ) (singleHop x y) :=
  (h.up x).mul (h.down y)

theorem Reorder.contact (h : Reorder M) (x y : X ⊕ Y) :
    Through (twoLayer M) (liftField (fields X Y x * (fields X Y y)ᴴ)) (liftField (singleHop x y)) :=
  (channel_push (h.hop x y) .one).add (channel_push .one (h.hop x y))


end Virtual

end Exciton
