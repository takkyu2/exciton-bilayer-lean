module

public import Exciton.EventRaise

/-! Evaluating the commutator with the receiving component's lowering operator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

set_option maxHeartbeats 1200000
open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

theorem event_lowerX (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')
    (hx : Lᶜ.card < L.card) (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card)
    (kl : O'ᶜ.card ≤ n) (kr : n < O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (hq : UnitState f U Q) (C : Matrix X Y ℂ) :
    star (population M P) ⬝ᵥ bracket (orientation g f U C) (riseX L)ᴴ *ᵥ population M Q =
      -bond h k hx (kl.trans_lt kr) C * (rung O' n:ℂ) * ((2:ℂ)*m - Fintype.card X) := by
  let j := bond h k hx (kl.trans_lt kr) C
  let A := orientation g f U C
  have upX : star (population M P) ⬝ᵥ (riseX L)ᴴ *ᵥ A *ᵥ population M Q =
      -j * (rung O' n:ℂ) * above L m := by
    rw [← inner_swap]
    rcases hr.eq_or_lt with e|e
    · rw [poleX_high h hs hl e hm P,star_zero,zero_dotProduct]
      simp [above,e]
    have hn := h.unit (Nat.le_trans e (card_le_univ L))
    rw [stepX_up h hs hl e hm hn P,star_smul,Complex.star_def,Complex.conj_ofReal,
      smul_dotProduct,smul_eq_mul]
    change _ * event g f U C M Q _ P = _
    rw [event_exact h hs k ks hl e kl kr hm hq hn hp,above,← rung_sq hl e]
    dsimp only [j]; ring
  have downX : star (population M P) ⬝ᵥ A *ᵥ (riseX L)ᴴ *ᵥ population M Q =
      -j * (rung O' n:ℂ) * below L m := by
    rcases hl.eq_or_lt with e|e
    · rw [poleX_low h hs e.symm hr hm Q,mulVec_zero,dotProduct_zero]
      simp [below,← e]
    cases m with
    | zero => omega
    | succ i =>
      have hi : Lᶜ.card ≤ i := by omega
      have hw := h.unit ((Nat.le_succ i).trans (hr.trans (card_le_univ _)))
      rw [stepX_down h hs hi hr hw hm Q,mulVec_smul,dotProduct_smul,smul_eq_mul]
      change _ * event g f U C _ Q M P = _
      rw [event_exact h hs k ks hi hr kl kr hw hq hm hp,← sq_back hi hr]
      dsimp only [j]; ring
  change star (population M P) ⬝ᵥ (A * (riseX L)ᴴ - (riseX L)ᴴ * A) *ᵥ population M Q = _
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,upX,downX,← change_weight L]
  dsimp only [j]; ring


end Virtual

end Exciton
