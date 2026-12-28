module

public import Exciton.LayerSafe

/-! A finite weak bond on the whole Fock space, unitarity, number conservation and a cubic error. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

variable {δ : ℝ} {z : ℂ}

def localTurn (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) :=
  rotor (productFrame h k L O') (green (unionH_hermitian g f U)) (threaded C z)

def coupled (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) (z : ℂ) (t : ℝ) :=
  unionH g f U + t • threaded C z

def after (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) (t : ℝ) :=
  actBy (t • localTurn h k L O' C z) (coupled g f U C z t)

def localCost (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) :=
  cubicBound (localTurn h k L O' C z) (unionH g f U) (threaded C z)

variable (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)

theorem local_skew (h : Connected g U) (k : Connected f U) (L : Finset X)
    (O' : Finset Y) (C : Matrix X Y ℂ) (hz : conj z = z⁻¹) :
    (localTurn h k L O' C z)ᴴ = -localTurn h k L O' C z :=
  rotor_skew _ (green_hermitian _) (threaded_adj C z hz)

theorem local_unitary (h : Connected g U) (k : Connected f U) (L : Finset X)
    (O' : Finset Y) (C : Matrix X Y ℂ) (hz : conj z = z⁻¹) (t : ℝ) :
    exp (t • localTurn h k L O' C z) * (exp (t • localTurn h k L O' C z))ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,local_skew h k L O' C hz,
    smul_neg,turn_inverse]

include hs hx ks hy

theorem local_count (C : Matrix X Y ℂ) (z : ℂ) (b : Bool) :
    Commute (localTurn h k L O' C z) (layers X Y b) :=
  rotor_commutes (product_gap h hs hx k ks hy) (layers_union g f U b) (layers_both C z b)

theorem local_estimate (hc : Aligned L O' C δ) (hz : z ≠ 0) {t : ℝ}
    (ht : |t| * ‖localTurn h k L O' C z‖ ≤ 1) :
    ‖(productFrame h k L O')ᴴ * after h k L O' C z t * productFrame h k L O' -
      t^2 • phasedLaw h k L O' C δ z‖ ≤ localCost h k L O' C z * |t|^3 := by
  rw [← phased_compress h hs k ks hc hz]
  exact (product_gap h hs hx k ks hy).compress (threaded_vanish h k L O' C z) ht


end Virtual

end Exciton
