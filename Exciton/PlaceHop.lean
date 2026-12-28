module

public import Exciton.Place

/-! Transport all one-body operators with the actual fermion ordering. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

def doubleMap (M : Change X Y Z) := channel M M

namespace Place
variable (h : Place e M)
include h

theorem double : (doubleMap M)ᴴ * doubleMap M = 1 := channel_orth h.iso h.iso

theorem both : doubleMap M * (doubleMap M)ᴴ = 1 := by
  rw [doubleMap,channel_adjoint,channel_mul,h.onto,channel_one]

theorem hop (i j : X ⊕ Y) :
    Through M (fields X Y i * (fields X Y j)ᴴ) (singleHop (e i) (e j)) :=
  (h.agree i true).mul (h.agree j false)

theorem left (x x' : X) :
    Through M (singleHop x x' ⊗ₖ (1:Mat (Finset Y)))
      (singleHop (e (.inl x)) (e (.inl x'))) := by
  rw [← first_side]; exact h.hop _ _

theorem right (y y' : Y) :
    Through M ((1:Mat (Finset X)) ⊗ₖ singleHop y y')
      (singleHop (e (.inr y)) (e (.inr y'))) := by
  rw [← last_side]; exact h.hop _ _

theorem adj {A : Mat (Both X Y)} {B : Mat (Fock Z)}
    (he : Through (doubleMap M) A B) : Through (doubleMap M) Aᴴ Bᴴ := by
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul] at ht
  have hs := congrArg (fun R => doubleMap M * R * doubleMap M) ht
  rw [← Matrix.mul_assoc,h.both,Matrix.one_mul,Matrix.mul_assoc (doubleMap M) (Bᴴ * _),
    Matrix.mul_assoc Bᴴ,h.double,Matrix.mul_one] at hs
  exact hs

end Place


end Embed

end Exciton
