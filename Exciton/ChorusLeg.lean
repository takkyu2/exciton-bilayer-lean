module

public import Exciton.ChorusFrame

/-! The register label chooses the left leg in the opposite Boolean convention to the physical tree index. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m n : ℕ}
    {g : Net X E} {U : ℝ} {L : Finset X} {i j : Magnet.Band L}

open Coupled
open scoped Kronecker

def song (n : ℕ) (e : Bool) := if e then Coupled.raise n else (Coupled.raise n)ᴴ

theorem song_pull (hn : n + Lᶜ.card = L.card) (e : Bool) (x y : Magnet.Band L) :
    song n e ((numbers hn).symm x) ((numbers hn).symm y) = vocal L e x y := by
  obtain ⟨x,rfl⟩ := (numbers hn).surjective x
  obtain ⟨y,rfl⟩ := (numbers hn).surjective y
  cases e <;> simp only [song,vocal,Bool.false_eq_true,ite_true,ite_false,Equiv.symm_apply_apply,
    of_apply,rise,descend,number_step,number_rung]

theorem song_left (hn : n + Lᶜ.card = L.card) (e : Bool) :
    (ladder n true e).submatrix (labels hn).symm (labels hn).symm = vocal L e ⊗ₖ 1 := by
  have he : ladder n true e = song n e ⊗ₖ 1 := by
    cases e <;> simp [ladder,song,leftUp,conjTranspose_kronecker]
  rw [he]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp [labels,kroneckerMap_apply,Matrix.one_apply,song_pull]

theorem song_right (hn : n + Lᶜ.card = L.card) (e : Bool) :
    (ladder n false e).submatrix (labels hn).symm (labels hn).symm = 1 ⊗ₖ vocal L e := by
  have he : ladder n false e = 1 ⊗ₖ song n e := by
    cases e <;> simp [ladder,song,rightUp,conjTranspose_kronecker]
  rw [he]
  ext ⟨x,y⟩ ⟨u,v⟩
  simp [labels,kroneckerMap_apply,Matrix.one_apply,song_pull]

end Embed

end Exciton
