module

public import Exciton.Threaded
public import Exciton.TurnCompress

/-! A directed spin exchange carries twice the contact phase, with an unchanged longitudinal coupling. -/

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

def forwardLaw (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) : Mat (Magnet.Band L × Magnet.Band O') :=
  if hx : Lᶜ.card < L.card ∧ O'ᶜ.card < O'.card then
    Matrix.of fun i j =>
      outEntry L O' (bond h k hx.1 hx.2 C) i.1.val i.2.val j.1.val j.2.val
  else 0

def phasedLaw (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (δ : ℝ) (z : ℂ) :=
  law h k L O' C δ + (z^2-1) • forwardLaw h k L O' C +
    ((z⁻¹)^2-1) • (forwardLaw h k L O' C)ᴴ

theorem forward_compress (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (C : Matrix X Y ℂ) :
    (productFrame h k L O')ᴴ * orientation g f U C * productFrame h k L O' =
      forwardLaw h k L O' C := by
  ext ⟨a,b⟩ ⟨m,n⟩
  rw [compress_product,forwardLaw]
  split
  · next hy =>
      exact oriented_entry h hs k ks hy.1 hy.2 (band_lo m) (band_hi m) (band_lo n)
        (band_hi n) (band_lo a) (band_hi a) (band_lo b) (band_hi b)
        (h.unit _) (k.unit _) (h.unit _) (k.unit _) C
  next hy =>
    rw [Matrix.zero_apply]
    by_contra ht
    have he := (grade_orient g f U C).forward ht
    exact hy ⟨(band_lo m).trans_lt (show m.val < L.card by have := band_hi a; dsimp at he; omega),
      (band_lo b).trans_lt (show b.val < O'.card by have := band_hi n; dsimp at he; omega)⟩

theorem phased_compress (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') {δ : ℝ} (hc : Aligned L O' C δ)
    {z : ℂ} (hz : z ≠ 0) :
    (productFrame h k L O')ᴴ * twistedH g f U C z * productFrame h k L O' =
      phasedLaw h k L O' C δ z := by
  rw [phasedLaw,← virtual_compress h hs k ks hc,← forward_compress h hs k ks C,
    twisted_eq g f U C hz,virtual_eq,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,sub_smul,one_smul,
    Matrix.mul_assoc]
  abel


end Virtual

end Exciton
