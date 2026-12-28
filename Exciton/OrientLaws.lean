module

public import Exciton.OrientState

/-! Orientation independence for the resolvent, full contact matrix and spin law, including its scalar shift. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {g : Net X E}
  {n : ℕ} {x y : X} {U : ℝ} {L : Finset X}
open Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {Y R : Type} [DecidableEq Y] [Fintype Y] [Fintype R] {f : Net Y R} {O' : Finset Y}
  {m : ℕ} {C : Matrix X Y ℂ}
  (a : E → Bool) (b : R → Bool)

theorem direct_part (h : Connected g U) (n : ℕ) :
    Virtual.part (direct g a) n U = Virtual.part g n U := by
  rw [Virtual.part,Virtual.part,direct_drift,direct_energy a h]

theorem direct_bond (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card) (C : Matrix X Y ℂ) :
    Virtual.bond (direct_connected a h) (direct_connected b k) hx hy C =
      Virtual.bond h k hx hy C := by
  simp only [Virtual.bond,direct_state a h,direct_state b k,Virtual.exchange,pairPart,direct_part a h,direct_part b k]

theorem direct_big (h : Connected g U) : largePart (direct g a) U = largePart g U := by
  exact congrArg₂ (fun (D : Mat (Finset X)) (r : ℝ) => -D - (r/2) • (1 : Mat (Finset X)))
    (direct_drive a g U) (bottom_eq (atHalf_hermitian (direct g a) U)
      (atHalf_hermitian g U) (direct_half a h))

theorem direct_union (h : Connected g U) (k : Connected f U) :
    unionH (direct g a) (direct f b) U = unionH g f U := by
  simp only [unionH,combined,direct_big a h,direct_big b k]

theorem equal_stays {I : Type} [DecidableEq I] [Fintype I] {A B : Mat I}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (he : A=B) (V : Mat I) :
    stays (green ha) V = stays (green hb) V := by subst B; rfl

theorem direct_returns (h : Connected g U) (k : Connected f U) (C : Matrix X Y ℂ) :
    returns (direct g a) (direct f b) U C = returns g f U C := by
  exact equal_stays (unionH_hermitian (direct g a) (direct f b) U)
    (unionH_hermitian g f U) (direct_union a b h k) (liftField (Virtual.bridge C))

theorem direct_law (h : Connected g U) (k : Connected f U)
    (L : Finset X) (O' : Finset Y) (C : Matrix X Y ℂ) (δ : ℝ) :
    law (direct_connected a h) (direct_connected b k) L O' C δ = law h k L O' C δ := by
  unfold law
  split <;> simp only [closedShift,Virtual.offset,Virtual.price,direct_state a h,direct_state b k,direct_bond a b h k,direct_returns a b h k]

end Atlas

end Exciton
