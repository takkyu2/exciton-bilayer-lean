module

public import Exciton.PoleSolve
public import Exciton.PoleLift

/-! Parallel and antiparallel saturated sectors, including interference between all contact edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


theorem enter_full (hs : Alternating g L) (hr : Minimal g L)
    (f : Net Y R) (C : Matrix X Y ℂ) (n : ℕ) :
    Test (pairFloor g f) (pairSlope g f) (pairLine X Y L.card n) (hopIn C) 0 0 := by
  apply zero_test (hop_projection ..)
  rw [pairFloor_line]
  exact twice_zero (narrow_up hs hr ..)

theorem leave_full (ks : Alternating f O') (kr : Minimal f O')
    (g : Net X E) (C : Matrix X Y ℂ) (m : ℕ) :
    Test (pairFloor g f) (pairSlope g f) (pairLine X Y m O'.card) (hopIn C)ᴴ 0 0 := by
  apply zero_test (adjoint_cut (pair_cut g f) (hop_projection ..) (carry_comm ..))
  rw [pairFloor_line,carry,lift_adj]
  exact twice_zero (narrow_down ks kr ..)

def rate (g : Net X E) (f : Net Y R) (C B : Matrix X Y ℂ) :=
  (restricted g f C * Bᴴ).trace.re

theorem enter_empty (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O')
    (he : restricted g f (transport g f B') = restricted g f C) :
    Test (pairFloor g f) (pairSlope g f) (pairLine X Y L.card O'ᶜ.card)
      (hopIn C)ᴴ ((carry g f B')ᴴ * pairFloor g f) (2*rate g f C B') := by
  have hp := pair_cut g f
  have hc := carry_comm g f C
  apply solve_test hp (slope_projection hs ks) (adjoint_cut hp (hop_projection ..) hc)
    (adjoint_comm hp hc) (adjoint_comm hp (carry_comm ..))
  · rw [pairFloor_line,square_action hs hr ks kr]
    exact narrow_same hs hr ks kr he
  rw [conjTranspose_conjTranspose,pairFloor_line,rate,← crossing_trace]
  exact twice_return (narrow_up hs hr ..) (narrow_value hs hr ks kr C B')

end Fermi

end Exciton
