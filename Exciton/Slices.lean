module

public import Exciton.LocalCore

/-! Complete family of spectator states after bringing active fermion modes to the front. -/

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


def slice (X : Type) [DecidableEq X] (r : Fock Y) : Matrix (Both X Y) (Fock X) ℂ :=
  Matrix.of fun i j => if i = (shuffle X Y).symm (j,r) then 1 else 0

omit [Fintype X] [Fintype Y] in
theorem slice_entry (i : Both X Y) (j : Fock X) (r : Fock Y) :
    slice X r i j = if (shuffle X Y i).2 = r then
      if (shuffle X Y i).1 = j then 1 else 0 else 0 := by
  simp only [slice,of_apply,Equiv.eq_symm_apply,Prod.ext_iff]
  split_ifs <;> simp_all

theorem slice_unit (r : Fock Y) : (slice X r)ᴴ * slice X r = 1 := by
  ext i j
  simp [slice,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem slice_full (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    ∑ r : Fock Y, slice X r * (slice X r)ᴴ = 1 := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,slice_entry]
  have he : i = j ↔ (shuffle X Y i).1 = (shuffle X Y j).1 ∧
      (shuffle X Y i).2 = (shuffle X Y j).2 := by
    rw [← Prod.ext_iff,(shuffle X Y).injective.eq_iff]
  simp [ite_mul,Matrix.one_apply,he,ite_and,eq_comm]
  split_ifs <;> simp

theorem slice_pad (A : Mat (Fock X)) (r : Fock Y) :
    Through (slice X r) (pad Y A) A := by
  rw [Through]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  have hl (k : Both X Y) : slice X r k j =
      if k = (shuffle X Y).symm (j,r) then 1 else 0 := rfl
  simp only [hl,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp [pad,lace,slice_entry,Matrix.one_apply,ite_mul]


end Embed

end Exciton
