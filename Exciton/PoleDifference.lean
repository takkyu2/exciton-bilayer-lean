module

public import Exciton.PoleCheck

/-! The exchange constant from the exact difference of two saturated return energies. -/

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


def north (hx : Lᶜ.card ≤ L.card) : Magnet.Band L := ⟨L.card,mem_Icc.mpr ⟨hx,le_rfl⟩⟩
def south (hx : Lᶜ.card ≤ L.card) : Magnet.Band L := ⟨Lᶜ.card,mem_Icc.mpr ⟨le_rfl,hx⟩⟩
def width (L : Finset X) : ℝ := (L.card:ℝ) - Lᶜ.card

theorem width_pos (hx : Lᶜ.card < L.card) : 0 < width L :=
  sub_pos.mpr (by exact_mod_cast hx)

theorem price_difference (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C 1)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card) :
    Virtual.bond h k hx hy C * (width L:ℂ) * (width O':ℂ) =
    Virtual.price g f U C (h.vec (band_size (north hx.le))) (k.vec (band_size (north hy.le))) -
    Virtual.price g f U C (h.vec (band_size (north hx.le))) (k.vec (band_size (south hy.le))) := by
  rw [price_exact h hs k ks hc hx hy (band_lo _) (band_hi _) (band_lo _) (band_hi _)
      (h.unit (band_size (north hx.le))) (k.unit (band_size (north hy.le))),
    price_exact h hs k ks hc hx hy (band_lo _) (band_hi _) (band_lo _) (band_hi _)
      (h.unit (band_size (north hx.le))) (k.unit (band_size (south hy.le)))]
  simp only [longitudinal,north,south,width,← card_add_card_compl L,
    ← card_add_card_compl O',Nat.cast_add,Complex.ofReal_sub,Complex.ofReal_natCast,
    Complex.ofReal_one]
  ring

theorem four_returns {u v w z : ℂ} (a : ℝ)
    (h₁ : ‖(U:ℂ)*u - ((0:ℝ):ℂ)‖ < ε/4) (h₂ : ‖(U:ℂ)*v - ((0:ℝ):ℂ)‖ < ε/4)
    (h₃ : ‖(U:ℂ)*w - (a:ℂ)‖ < ε/4) (h₄ : ‖(U:ℂ)*z - ((0:ℝ):ℂ)‖ < ε/4) :
    ‖(U:ℂ) * (-(u+v) - -(w+z)) - (a:ℂ)‖ < ε := by
  simp only [Complex.ofReal_zero,sub_zero] at h₁ h₂ h₄
  rw [show (U:ℂ)*(-(u+v) - -(w+z)) - a =
      -((U:ℂ)*u+U*v) + (((U:ℂ)*w - a)+U*z) by ring]
  apply (norm_add_le ..).trans_lt
  rw [norm_neg]
  apply (add_le_add (norm_add_le ..) (norm_add_le ..)).trans_lt
  linarith

end Fermi

end Exciton
