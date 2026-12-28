module

public import Exciton.Isolate

/-! Both species have the same number on each column of the exact low band. -/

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


def mark (X : Type) [Fintype X] [DecidableEq X] := channel (parity X) (parity X)

theorem mark_adj : (mark X).IsHermitian := by
  rw [IsHermitian,mark,channel_adjoint,parity_adj]

theorem mark_slot (m : ℕ) : mark X * slot m = slot m := by
  rw [mark,← dock_slot,channel_mul,dock_sign]
  ext i j
  simp only [channel,kroneckerMap_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    map_mul,map_pow,map_neg,map_one]
  rw [mul_mul_mul_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem mark_frame (h : Connected g U) (L : Finset X) :
    mark X * frame h L = frame h L := by
  ext i k
  change (mark X *ᵥ (Magnet.wave h k)) i = Magnet.wave h k i
  rw [Magnet.wave,Matrix.mulVec_mulVec,mark_slot]

def gapSize (h : Connected g U) (L : Finset X) :=
  bandGap (atHalf_hermitian g U) (frame h L)

def bandProj (h : Connected g U) (L : Finset X) := frame h L * (frame h L)ᴴ

theorem mark_proj (h : Connected g U) (L : Finset X) :
    mark X * bandProj h L = bandProj h L := by
  rw [bandProj,← Matrix.mul_assoc,mark_frame]

theorem band_well (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card) :
    Well (isolated id g U) (bandProj h L) (gapSize h L) := by
  rw [isolate_id h.proper]
  exact well_of_gapped (single_gap (frame_floor h hs hx))


end Embed

end Exciton
