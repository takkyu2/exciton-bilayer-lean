module

public import Exciton.PairRows

/-! Cancellation criterion for the string on the second component of an active pair. -/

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
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

def shade (Y : Type) [Fintype Y] [DecidableEq Y] (s : Fock X) :=
  channel ((parity Y)^s.1.card) ((parity Y)^s.2.card)

omit [Fintype X] [DecidableEq X] in
theorem shade_square (s : Fock X) : shade Y s * shade Y s = 1 := by
  have hh (k : ℕ) : parity Y ^ k * parity Y ^ k = 1 := by
    rw [← pow_add,← two_mul,pow_mul,sq,parity_sq,one_pow]
  rw [shade,channel_mul,hh,hh,channel_one]

omit [Fintype X] [DecidableEq X] in
theorem shade_adj (s : Fock X) : (shade Y s).IsHermitian := by
  rw [IsHermitian,shade,channel_adjoint,conjTranspose_pow,conjTranspose_pow,parity_adj]

theorem to_second (h : TwoRead p q K) (k : TwoRead p q K') (ha : Delivers q D B)
    {s : Fock X} (he : Commute (shade Y s) D) :
    Through (rightSlice (channel K K') s) D B := by
  have ht := ha _ _ (h.late s.1) (k.late s.2)
  rw [← channel_mul,← pair_right_rows] at ht
  change Through (shade Y s * rightSlice (channel K K') s) D B at ht
  have hu := in_order (show Through (shade Y s) D D from he.symm.eq) ht
  rw [← Matrix.mul_assoc,shade_square,
    Matrix.one_mul] at hu
  exact hu


end Embed

end Exciton
