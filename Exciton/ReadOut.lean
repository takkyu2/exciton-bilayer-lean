module

public import Exciton.LocalView

/-! All partial matrix elements in spectator configurations are local fermion representations. -/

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

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}

def takeRow (M : Change X Y Z) (s : Finset Y) : View X Z := Matrix.of fun i j => M (i,s) j

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem row_right (M : Change X Y Z) (s : Finset Y) (A : Mat (Finset Z)) :
    takeRow (M*A) s = takeRow M s * A := by rfl

omit [Fintype Z] [DecidableEq X] [DecidableEq Z] in
theorem row_left (M : Change X Y Z) (s : Finset Y) (A : Mat (Finset X)) :
    takeRow ((A ⊗ₖ 1)*M) s = A * takeRow M s := by
  ext i j
  simp [takeRow,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem Place.row (h : Place e M) (s : Finset Y) : Reads (e ∘ Sum.inl) (takeRow M s) := by
  intro x b
  have ht : Through M (bit x b ⊗ₖ (1:Mat (Finset Y))) (bit (e (.inl x)) b) := by
    have hh := h.agree (.inl x) b
    cases b <;> simpa only [orders,fields,Sum.elim_inl,conjTranspose_kronecker,conjTranspose_one,
      Bool.false_eq_true,ite_false,ite_true,bit_adj,Bool.not_true] using hh
  rw [Through,← row_left,ht,row_right]
  rfl

omit [Fintype Z] [DecidableEq Z] in
theorem pull_rows (M : Change X Y Z) (s : Fock Y) :
    pull M s = channel (takeRow M s.1) (takeRow M s.2) := by
  ext i j
  simp [pull,slice,Matrix.mul_apply,doubleMap,channel,takeRow,shuffle,ite_mul]

theorem Place.complete (h : Place e M) (A : Mat (Fock X)) :
    Delivers (e ∘ Sum.inl) A (corner (doubleMap M) (pad Y A)) := by
  refine view_extend (ι:=Fock Y) (fun r => h.row r.1) (fun r => h.row r.2) ?_ ?_
  · simpa only [pull_rows] using h.pull_total
  intro r
  rw [← pull_rows]
  exact in_order (pad_slice A r) (h.push _)


end Embed

end Exciton
