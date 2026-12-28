module

public import Exciton.DimStep

/-! Every real contact with matched colors involving a spin-zero component only shifts the energy. -/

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
variable {a b : ℕ} {T : Mat (Fixed X a)} {W : Mat (Fixed Y b)}
    {A : Mat (Both X Y)} {r : ℤ}

def closedShift (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) :=
  price g f U C (h.vec (card_le_univ Lᶜ)) (k.vec (card_le_univ O'ᶜ))

theorem flat_price (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') {δ : ℝ} (hc : Aligned L O' C δ)
    (he : Lᶜ.card = L.card ∨ O'ᶜ.card = O'.card)
    (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card) (kl : O'ᶜ.card ≤ n) (kr : n ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) :
    price g f U C M P = closedShift h k L O' C := by
  induction m,hl using Nat.le_induction with
  | succ i hi ih =>
    have hb := h.unit ((Nat.le_succ i).trans (hr.trans (card_le_univ _)))
    rw [dim_X h hs k ks hc hi hr (by omega) kl kr hb hm hp]
    exact ih (by omega) hb
  | base =>
    induction n,kl using Nat.le_induction with
    | succ i hi ih =>
      have hb := k.unit ((Nat.le_succ i).trans (kr.trans (card_le_univ _)))
      rw [dim_Y h hs k ks hc (by omega) le_rfl hr hi kr hm hb hp]
      exact ih (by omega) hb
    | base =>
      rw [(h.unit _).unique h (card_le_univ _) hm,(k.unit _).unique k (card_le_univ _) hp]
      rfl

set_option maxHeartbeats 800000 in
theorem closed_entry (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (he : Lᶜ.card = L.card ∨ O'ᶜ.card = O'.card)
    (hma : Lᶜ.card ≤ m) (hmb : m ≤ L.card) (hna : O'ᶜ.card ≤ n) (hnb : n ≤ O'.card)
    (haa : Lᶜ.card ≤ a) (hab : a ≤ L.card) (hba : O'ᶜ.card ≤ b) (hbb : b ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (ht : UnitState g U T) (hw : UnitState f U W) {δ : ℝ} (hc : Aligned L O' C δ) :
    star (population T W) ⬝ᵥ virtualH g f U C *ᵥ population M P =
      if a = m ∧ b = n then closedShift h k L O' C else 0 := by
  have hu := grade_orient g f U C
  have h1 : star (population T W) ⬝ᵥ orientation g f U C *ᵥ population M P = 0 := by
    by_contra nh; have := hu.forward nh; omega
  have h2 : star (population M P) ⬝ᵥ orientation g f U C *ᵥ population T W = 0 := by
    by_contra nh; have := hu.forward nh; omega
  rw [virtual_eq,add_mulVec,add_mulVec,dotProduct_add,dotProduct_add,pair_adj,h1,h2,
    map_zero,add_zero,add_zero]
  split
  · next ha =>
      obtain ⟨rfl,rfl⟩ := ha
      rw [hm.unique h (hab.trans (card_le_univ _)) ht,hp.unique k (hbb.trans (card_le_univ _)) hw]
      exact flat_price h hs k ks hc he hma hmb hna hnb hm hp
  next ha =>
    by_contra ht
    exact ha ((grade_return g f U C).neutral ht)


end Virtual

end Exciton
