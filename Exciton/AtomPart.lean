module

public import Exciton.AtomUnit

/-! An isolated singleton sends a single virtual fermion into a state of cost exactly the on-site interaction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

theorem layer (h : Connected g U) (hn : n ≤ Fintype.card Unit) :
    Virtual.part g n U + Virtual.part g n U =
      U • ((n : ℝ) • (1 : Mat (Fixed Unit n))) := by
  have hh := rests h.proper (h.unit hn)
  have he := hh.conserves
  rw [one_state h hn,Matrix.mul_one,Matrix.one_mul,hh.drift.eq] at he
  have hb : n=0 ∨ n=1 := by rw [Fintype.card_unit] at hn; omega
  rcases hb with rfl|rfl <;> simpa [probe,probe_val] using he

theorem atom_part (h : Connected g U) (hn : n ≤ Fintype.card Unit) :
    Virtual.part g n U = (U/2*n:ℝ) • (1 : Mat (Fixed Unit n)) := by
  have he := layer h hn
  calc
    _ = (1/2:ℝ) • (Virtual.part g n U + Virtual.part g n U) := by module
    _ = _ := by rw [he]; module

theorem two_part (h : Connected g U) (k : Connected f U)
    (hm : m ≤ Fintype.card Unit) (hn : n ≤ Fintype.card Unit) (he : m+n=1) :
    pairPart g f m n U = (U/2:ℝ) • (1 : Mat (Virtual.Duo Unit Unit m n)) := by
  rw [pairPart,tandem,atom_part h hm,atom_part k hn,smul_kronecker,kronecker_smul,one_kronecker_one]
  rw [← add_smul,← mul_add,← Nat.cast_add,he,Nat.cast_one,mul_one]

theorem disjoint {B : Matrix (Virtual.Duo Unit Unit 1 0) (Virtual.Duo Unit Unit 0 1) ℂ}
    (x : Unit ⊕ Unit) :
    pairProbe Unit Unit 1 0 x * B * (pairProbe Unit Unit 0 1 x)ᴴ = 0 := by
  rcases x with u|u <;> cases u <;> simp [pairProbe,Virtual.together,probe,probe_val]

theorem transfer_cost (h : Connected g U) (k : Connected f U)
    (B : Matrix (Virtual.Duo Unit Unit 1 0) (Virtual.Duo Unit Unit 0 1) ℂ) :
    Virtual.loss (pairPart g f 1 0 U) (pairPart g f 0 1 U) (pairProbe Unit Unit 1 0)
      (pairProbe Unit Unit 0 1) U B = U • B := by
  rw [Virtual.loss_apply,two_part (m:=1) (n:=0) h k (by decide) (by decide) rfl,
    two_part (m:=0) (n:=1) h k (by decide) (by decide) rfl]
  simp only [disjoint,sum_const_zero,smul_zero,sub_zero,conjTranspose_smul,
    conjTranspose_one,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  module

end Atom

end Exciton
