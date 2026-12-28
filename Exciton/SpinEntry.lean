module

public import Exciton.SpinSelect

/-! Diagonal and directed entries under the number constraints, including all selection zeros. -/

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

def mainEntry (X Y : Type) [Fintype X] [Fintype Y]
    (s j : ℂ) (δ : ℝ) (a b m n : ℕ) :=
  if a = m ∧ b = n then s + longitudinal X Y j δ m n else 0

def outEntry (L : Finset X) (O' : Finset Y) (j : ℂ) (a b m n : ℕ) :=
  if a = m + 1 ∧ n = b + 1 then -j * (rung L m:ℂ) * rung O' b else 0

theorem oriented_entry (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hma : Lᶜ.card ≤ m) (_hmb : m ≤ L.card) (hna : O'ᶜ.card ≤ n) (hnb : n ≤ O'.card)
    (haa : Lᶜ.card ≤ a) (hab : a ≤ L.card) (hba : O'ᶜ.card ≤ b) (_hbb : b ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (ht : UnitState g U T) (hw : UnitState f U W) (C : Matrix X Y ℂ) :
    star (population T W) ⬝ᵥ orientation g f U C *ᵥ population M P =
      outEntry L O' (bond h k hx hy C) a b m n := by
  unfold outEntry
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      exact event_exact h hs k ks hma hab hba hnb hm hp ht hw C
  next he =>
    by_contra ht
    exact he ((grade_orient g f U C).forward ht)

theorem return_entry (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hma : Lᶜ.card ≤ m) (hmb : m ≤ L.card) (hna : O'ᶜ.card ≤ n) (hnb : n ≤ O'.card)
    (_haa : Lᶜ.card ≤ a) (hab : a ≤ L.card) (_hba : O'ᶜ.card ≤ b) (hbb : b ≤ O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (ht : UnitState g U T) (hw : UnitState f U W) {δ : ℝ} (hc : Aligned L O' C δ) :
    star (population T W) ⬝ᵥ returns g f U C *ᵥ population M P =
      mainEntry X Y (offset h k hx hy C δ) (bond h k hx hy C) δ a b m n := by
  unfold mainEntry
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      rw [hm.unique h (hab.trans (card_le_univ _)) ht,hp.unique k (hbb.trans (card_le_univ _)) hw]
      exact price_exact h hs k ks hc hx hy hma hmb hna hnb hm hp
  next he =>
    by_contra ht
    exact he ((grade_return g f U C).neutral ht)


end Virtual

end Exciton
