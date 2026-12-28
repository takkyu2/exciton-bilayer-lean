module

public import Exciton.RelateWell
public import Exciton.Slices

/-! Direct sum over all spectator configurations under an arbitrary injective placement of active modes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}


def pull (M : Change X Y Z) (r : Fock Y) := (slice X r)ᴴ * doubleMap M

def energyAt (p : X → Z) (g : Net X E) (U : ℝ) (A : E → ℝ) :=
  U • (∑ x, siteOp (p x)) - (path p g A + (path p g A)ᴴ)

theorem pad_slice (A : Mat (Fock X)) (r : Fock Y) :
    Through (slice X r)ᴴ A (pad Y A) := by
  have ht := congrArg Matrix.conjTranspose (slice_pad Aᴴ r).symm
  rw [conjTranspose_mul,conjTranspose_mul,pad_adj,conjTranspose_conjTranspose] at ht
  exact ht

namespace Place
variable (h : Place e M)
include h

theorem pull_unit (r : Fock Y) : pull M r * (pull M r)ᴴ = 1 := by
  rw [pull,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (doubleMap M),h.both,
    Matrix.one_mul,conjTranspose_conjTranspose,slice_unit]

theorem pull_total : ∑ r, (pull M r)ᴴ * pull M r = 1 := by
  simp only [pull,conjTranspose_mul,conjTranspose_conjTranspose]
  simp_rw [Matrix.mul_assoc,← Matrix.mul_assoc (slice X _)]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,slice_full,Matrix.one_mul,h.double]

theorem pull_energy (hg : Proper g) (U : ℝ) (A : E → ℝ) (r : Fock Y) :
    Through (pull M r) (centeredFlow g U A) (energyAt (e ∘ Sum.inl) g U A) := by
  rw [pull]
  apply in_order (pad_slice _ _)
  rw [centeredFlow_eq hg]
  change Through _ (pad Y (energyAt id g U A)) _
  simp only [energyAt,pad_sub,pad_real,pad_sum,pad_add,← pad_adj]
  exact ((Through.sum _ fun x _ => h.interaction x).real U).sub
    ((h.flow g A).add (h.adj (h.flow g A)))

end Place


end Embed

end Exciton
