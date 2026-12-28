module

public import Exciton.Copies

/-! The exact second-order operator in every spectator slice is the phase-doubled contact law. -/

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
variable {J : Type} [Fintype J] [DecidableEq J]
    {W : Matrix (Both X Y) (Fock Z) ℂ}

def onFrame (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ θ : ℝ) :=
  productFrame h k L O' * phasedLaw h k L O' C δ (phase θ) * (productFrame h k L O')ᴴ

theorem frame_square (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ) (θ : ℝ) :
    let P := productFrame h k L O' * (productFrame h k L O')ᴴ
    onFrame h k L O' C δ θ = P * twistedH g f U C (phase θ) * P := by
  dsimp only [onFrame]
  rw [← phased_compress h hs k ks hc (phase_ne θ)]
  simp only [Matrix.mul_assoc]

theorem Together.spin (hw : Together p q g f U C θ W)
    (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (hc : Aligned L O' C δ) {P : Mat (Fock Z)}
    (hh : Well (isolated p g U + isolated q f U) P γ) :
    Through W (onFrame h k L O' C δ θ)
      (-(P * matrixLink p q C θ * green hh.adj * matrixLink p q C θ * P)) := by
  have hu := well_of_gapped (product_gap h hs hx k ks hy)
  have hp := projection_through hu hh hw.zero
  have hg := inverse_through hu hh hw.zero
  have ht := (((hp.mul hw.hop).mul hg).mul hw.hop).mul hp
  rw [frame_square h hs k ks hc θ]
  dsimp only [twistedH,via]
  simpa only [Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul] using ht.neg

theorem rebuild {I B : Type} [Fintype I] [Fintype B]
    {V : B → Matrix I J ℂ} {A : Mat I} {A' : Mat J}
    (hv : ∑ r, (V r)ᴴ * V r = 1) (ht : ∀ r, Through (V r) A A') :
    A' = ∑ r, corner (V r) A := by
  calc
    A' = (∑ r, (V r)ᴴ * V r) * A' := by rw [hv,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul]
      exact sum_congr rfl fun r _ => by rw [corner,Matrix.mul_assoc,← ht r,Matrix.mul_assoc]


end Embed

end Exciton
