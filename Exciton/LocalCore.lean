module

public import Exciton.BitSign
public import Exciton.GroundSign

/-! Install a connected component, including its gap and parity, into the ambient bilayer. -/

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


def doubled (S : Mat (Finset Z)) := channel S S

def pushBand (M : Change X Y Z) (h : Connected g U) (L : Finset X) :=
  corner (doubleMap M) (pad Y (bandProj h L))

structure Placed (D : Z → Prop) (A P : Mat (Fock Z)) (S : Mat (Finset Z)) (γ : ℝ) : Prop where
  well : Well A P γ
  signs : Signs D S
  fix : doubled S * P = P

namespace Place
variable (h : Place e M)
include h

theorem push (B : Mat (Both X Y)) : Through (doubleMap M) B (corner (doubleMap M) B) := by
  rw [Through,corner,← Matrix.mul_assoc,← Matrix.mul_assoc,h.both,Matrix.one_mul]

theorem installed (k : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card) :
    Placed (fun z => z ∈ Set.range (e ∘ Sum.inl)) (isolated (e ∘ Sum.inl) g U)
      (pushBand M k L) (localSign M) (gapSize k L) := by
  have hb := h.push (pad Y (bandProj k L))
  refine ⟨carry (pad_well (band_well k hs hx) Y) h.double (h.isolate g U) hb,h.signs,?_⟩
  have ht := channel_push h.through_sign h.through_sign
  rw [lace_channel,channel_one] at ht
  have he : Through (doubleMap M) (pad Y (mark X)) (doubled (localSign M)) := ht
  have hh := he.mul hb
  rw [← pad_mul,mark_proj] at hh
  exact faithful h.double hh hb

end Place

theorem install (hp : Function.Injective p) (k : Connected g U)
    (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card) :
    ∃ P S, Placed (fun z => z ∈ Set.range p) (isolated p g U) P S (gapSize k L) := by
  classical
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  exact ⟨_,_,h.installed k hs hx⟩


end Embed

end Exciton
