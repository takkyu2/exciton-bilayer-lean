module

public import Exciton.DoubleLift

/-! The exact action of a single-particle hopping on the pair ladder. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}

variable {X : Type} [DecidableEq X] {c : X → Mat I} {x y z : X}

structure Creators (c : X → Mat I) : Prop where
  odd : ∀ x y, c x * c y + c y * c x = 0
  pair : ∀ x y, (c x)ᴴ * c y + c y * (c x)ᴴ = if x = y then 1 else 0

theorem Creators.move (h : Creators c) (x y z : X) :
    c x * (c y)ᴴ * c z - c z * (c x * (c y)ᴴ) = if y = z then c x else 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (c z),eq_neg_of_add_eq_zero_left (h.odd z x),
    Matrix.neg_mul,sub_neg_eq_add,Matrix.mul_assoc (c x),← Matrix.mul_add,h.pair]
  split <;> simp

theorem Creators.sym (h : Creators c) (x y z : X) :
    bracket (liftField (c x * (c y)ᴴ)) (channel (c z) (c z)) =
      if y = z then channel (c x) (c y) + channel (c y) (c x) else 0 := by
  rw [commutator,h.move]
  split
  · next he => rw [he]
  simp

def stateSum [Fintype X] (c : X → Mat I) (σ : X → ℂ) :=
  ∑ x, σ x • channel (c x) (c x)

variable [Fintype X]

theorem Creators.sum_action (h : Creators c) (σ : X → ℂ) (x y : X) :
    bracket (liftField (c x * (c y)ᴴ)) (stateSum c σ) =
    σ y • (channel (c x) (c y) + channel (c y) (c x)) := by
  simp [stateSum,h.sym,smul_ite]

theorem Creators.zero (h : Creators c) (σ : X → ℂ) (x : X) (hy : σ y = 0) :
    Commute (liftField (c x * (c y)ᴴ)) (stateSum c σ) := by
  have ha := h.sum_action σ x y
  rw [hy,zero_smul] at ha
  exact sub_eq_zero.mp ha

theorem Creators.edge (h : Creators c) (σ : X → ℂ) (he : σ x + σ y = 0) :
    Commute (liftField (c x * (c y)ᴴ + c y * (c x)ᴴ)) (stateSum c σ) := by
  rw [lift_add]
  have ht := congrArg₂ (·+·) (h.sum_action σ x y) (h.sum_action σ y x)
  rw [add_comm (channel (c y) _),← add_smul,add_comm (σ y),he,zero_smul] at ht
  have hb : ∀ A B : Mat (I × I), bracket A B = A*B-B*A := fun _ _ => rfl
  rw [hb,hb] at ht
  rw [Commute,SemiconjBy,Matrix.add_mul,Matrix.mul_add,← sub_eq_zero]
  convert ht using 1
  abel


end Virtual

end Exciton
