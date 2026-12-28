module

public import Exciton.PoleGuard
public import Exciton.PoleRank

/-! Specialize charged resolvent convergence to a normalized product ground state in its two canonical sectors. -/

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

variable {i : Magnet.Band L} {j : Magnet.Band O'}
    {V T : Mat (Both X Y)} {ε : ℝ}


def state (h : Connected g U) (k : Connected f U) (i : Magnet.Band L) (j : Magnet.Band O') :=
  Embed.unitAt (productFrame h k L O') (i,j) (i,j)

def expectation (h : Connected g U) (k : Connected f U) (i : Magnet.Band L) (j : Magnet.Band O')
    (A : Mat (Both X Y)) :=
  ((productFrame h k L O')ᴴ * A * productFrame h k L O') (i,j) (i,j)

def chargeReturn (h : Connected g U) (k : Connected f U) (i : Magnet.Band L) (j : Magnet.Band O')
    (V : Mat (Both X Y)) :=
  expectation h k i j (Vᴴ * green (unionH_hermitian g f U) * V)

theorem state_line (h : Connected g U) (k : Connected f U) (i : Magnet.Band L)
    (j : Magnet.Band O') : pairLine X Y i.val j.val * state h k i j = state h k i j := by
  apply rank_fix
  rw [product_col,population,pairLine,twice,mulVec_mulVec,channel_mul,dockPair,
    ← mul_kronecker_mul,line_dock,line_dock]

theorem state_sign (h : Connected g U) (k : Connected f U) (i : Magnet.Band L)
    (j : Magnet.Band O') : signX X Y * state h k i j = state h k i j := by
  have he : signX X Y * productFrame h k L O' = productFrame h k L O' := by
    rw [signX,productFrame,lace,submatrix_mul_equiv,← mul_kronecker_mul,
      Embed.mark_frame,Matrix.one_mul]
  rw [state,Embed.unitAt,← Matrix.mul_assoc,← Matrix.mul_assoc,he]

theorem state_eq (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (i : Magnet.Band L) (j : Magnet.Band O') :
    unionH g f U * state h k i j = 0 := by
  have ht := product_gap h hs ((band_lo i).trans (band_hi i)) k ks
    ((band_lo j).trans (band_hi j))
  rw [state,Embed.unitAt,← Matrix.mul_assoc,← Matrix.mul_assoc,ht.low,Matrix.zero_mul,Matrix.zero_mul]

theorem state_norm (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (i : Magnet.Band L) (j : Magnet.Band O')
    (V : Mat (Both X Y)) (a : ℝ) :
    ‖U • (state h k i j * Vᴴ * green (unionH_hermitian g f U) * V * state h k i j)
      - a • state h k i j‖ = ‖(U:ℂ)*chargeReturn h k i j V - a‖ := by
  have ht := product_gap h hs ((band_lo i).trans (band_hi i)) k ks
    ((band_lo j).trans (band_hi j))
  simpa only [Matrix.mul_assoc,state,chargeReturn,expectation] using
    rank_eval ht.orth (i,j) (Vᴴ * green (unionH_hermitian g f U) * V) U a

end Fermi

end Exciton
