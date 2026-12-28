module

public import Exciton.AtomLaw
public import Exciton.ReservoirComponent

/-! Spectator sites are held fixed in the lift of the two-body exchange to each reservoir. -/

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

open Reservoir
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable {x y : X} {p q : Finset X}
def mark (x : X) (p : Finset X) := decide (x ∈ p)
def readPair (x y : X) (p : Finset X) := (asBit (mark x p),asBit (mark y p))
def agree (x y : X) (p q : Finset X) := ∀ z, z ≠ x → z ≠ y → (z ∈ p ↔ z ∈ q)

omit [Fintype X] in
theorem agree_eq (ha : agree x y p q) :
    p=q ↔ mark x p=mark x q ∧ mark y p=mark y q := by
  constructor
  · rintro rfl; simp
  rintro ⟨hx,hy⟩
  simp [mark] at hx hy
  ext z
  by_cases h : z=x
  · subst z; exact hx
  by_cases k : z=y
  · subst z; exact hy
  exact ha _ h k

omit [Fintype X] in
theorem agree_swap (ha : agree x y p q) :
    exchangeAt x y p = q ↔ mark x p=mark y q ∧ mark y p=mark x q := by
  have hb : agree x y (exchangeAt x y p) q := by
    intro z hx hy
    simpa [exchangeAt,Equiv.swap_apply_of_ne_of_ne hx hy] using ha z hx hy
  rw [agree_eq hb]
  simp [mark,exchangeAt,and_comm]

omit [Fintype X] in
theorem opposite_iff : opposite x y p ↔ mark x p ≠ mark y p := by
  simp [Reservoir.opposite,mark]

open Classical in
omit [Fintype X] in
theorem link_ideal (x y : X) (p q : Finset X) :
    link x y p q =
      if agree x y p q then ideal (mark x p) (mark y p) (mark x q) (mark y q) else 0 := by
  simp only [Reservoir.link,of_apply]
  by_cases ha : agree x y p q
  · rw [ite_eq_left ha,ideal]
    have he := agree_eq ha
    have hs := agree_swap ha
    have ho := opposite_iff (x:=x) (y:=y) (p:=p)
    split_ifs <;> grind
  rw [ite_eq_right ha]
  have ht : p ≠ q := by rintro rfl; exact ha (fun _ _ _ => Iff.rfl)
  have hz : exchangeAt x y p ≠ q := by
    rintro rfl
    apply ha
    intro z hx hy
    simp [exchangeAt,Equiv.swap_apply_of_ne_of_ne hx hy]
  simp [ht,hz]

open Classical in
def operator (h : Connected g U) (k : Connected f U) (x y : X) :=
  Matrix.of fun p q : Finset X =>
    if agree x y p q then law h k sites sites 1 1 (readPair x y p) (readPair x y q) else 0

omit [Fintype X] in
theorem link_exact (h : Connected g U) (k : Connected f U) (x y : X) :
    operator h k x y = (-(2/(U:ℂ))) • link x y := by
  ext p q
  rw [operator,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,link_ideal]
  simp only [readPair,local_law]
  split_ifs <;> simp

end Atom

end Exciton
