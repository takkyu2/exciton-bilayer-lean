module

public import Exciton.PriceDiff

/-! A single scalar shift and an exact longitudinal exchange term on the entire product of bands. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {δ : ℝ}

def longitudinal (X Y : Type) [Fintype X] [Fintype Y] (j : ℂ) (δ : ℝ) (m n : ℕ) :=
  δ * j / 2 * ((2:ℂ)*m - Fintype.card X) * ((2:ℂ)*n - Fintype.card Y)

def offset (h : Connected g U) (k : Connected f U) (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (C : Matrix X Y ℂ) (δ : ℝ) :=
  price g f U C (h.vec (card_le_univ Lᶜ)) (k.vec (card_le_univ O'ᶜ)) -
    longitudinal X Y (bond h k hx hy C) δ Lᶜ.card O'ᶜ.card

set_option maxHeartbeats 1000000 in
theorem price_exact (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) (kl : O'ᶜ.card ≤ n) (kr : n ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) :
    price g f U C M P =
      offset h k hx hy C δ + longitudinal X Y (bond h k hx hy C) δ m n := by
  induction m,hl using Nat.le_induction with
  | succ i hi ih =>
    have hb := h.unit ((Nat.le_succ i).trans (hr.trans (card_le_univ _)))
    have ht := price_X h hs k ks hc hi hr hy kl kr hb hm hp
    rw [ih (by omega) hb] at ht
    rw [sub_eq_iff_eq_add.mp ht,longitudinal,longitudinal,Nat.cast_succ]
    ring
  | base =>
    induction n,kl using Nat.le_induction with
    | succ i hi ih =>
      have hb := k.unit ((Nat.le_succ i).trans (kr.trans (card_le_univ _)))
      have ht := price_Y h hs k ks hc hx le_rfl hr hi kr hm hb hp
      rw [ih (by omega) hb] at ht
      rw [sub_eq_iff_eq_add.mp ht,longitudinal,longitudinal,Nat.cast_succ]
      ring
    | base =>
      rw [(h.unit _).unique h (card_le_univ _) hm,(k.unit _).unique k (card_le_univ _) hp,
        offset,sub_add_cancel]


end Virtual

end Exciton
