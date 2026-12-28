module

public import Exciton.SpinSlide

/-! All transverse matrix elements of the two-step operator with one common exchange constant. -/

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

def bond (h : Connected g U) (k : Connected f U) (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (C : Matrix X Y ℂ) :=
  exchange g f U (h.vec (card_le_univ Lᶜ)) (k.vec (Nat.le_trans hy (card_le_univ O')))
    (h.vec (Nat.le_trans hx (card_le_univ L))) (k.vec (card_le_univ O'ᶜ)) C /
    ((rung L Lᶜ.card:ℂ) * rung O' O'ᶜ.card)

theorem bond_pos (h : Connected g U) (k : Connected f U) (hx : Lᶜ.card < L.card)
    (hy : O'ᶜ.card < O'.card) (hc : C ≠ 0) : 0 < bond h k hx hy C :=
  div_pos (exchange_pos h.proper k.proper h.repels (h.unit _) (k.unit _) (h.unit _) (k.unit _) hc)
    (mul_pos (by exact_mod_cast rung_pos le_rfl hx) (by exact_mod_cast rung_pos le_rfl hy))

theorem event_exact (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hl : Lᶜ.card ≤ m) (hr : m < L.card) (kl : O'ᶜ.card ≤ n) (kr : n < O'.card)
    (hm : UnitState g U M) (hq : UnitState f U Q)
    (hn : UnitState g U N) (hp : UnitState f U P) (C : Matrix X Y ℂ) :
    event g f U C M Q N P =
    -bond h k (hl.trans_lt hr) (kl.trans_lt kr) C * (rung L m:ℂ) * rung O' n := by
  induction m,hl using Nat.le_induction with
  | succ i hi ih =>
    have hi' : i < L.card := by omega
    have ht := slideX h hs hi hr (h.unit (hi'.le.trans (card_le_univ _))) hm hn f C P Q
    rw [ih hi' (h.unit _) hm] at ht
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rung_pos hi hi').ne')
    rw [← ht]; ring
  | base =>
    induction n,kl using Nat.le_induction with
    | succ i hi ih =>
      have hi' : i < O'.card := by omega
      have ht := slideY k ks hi kr (k.unit (hi'.le.trans (card_le_univ _))) hp hq g C M N
      rw [ih hi' hp (k.unit _)] at ht
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rung_pos hi hi').ne')
      rw [← ht]; ring
    | base =>
      rw [event_value h hs k ks le_rfl hr le_rfl kr hm hq hn hp,
        (h.unit _).unique h (card_le_univ _) hm,(h.unit _).unique h (hr.trans_le (card_le_univ _)) hn,
        (k.unit _).unique k (card_le_univ _) hp,(k.unit _).unique k (kr.trans_le (card_le_univ _)) hq,
        bond,mul_assoc,neg_mul,div_mul_cancel₀ _ (mul_ne_zero
          (Complex.ofReal_ne_zero.mpr (rung_pos le_rfl hr).ne')
          (Complex.ofReal_ne_zero.mpr (rung_pos le_rfl kr).ne'))]


end Virtual

end Exciton
