module

public import Exciton.PlantPoles

/-! The commutator between the directed transfer and the donor's raising operator. -/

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

def above (L : Finset X) (m : ℕ) := ((m:ℂ)+1-Lᶜ.card)*(L.card-(m:ℂ))
def below (L : Finset X) (m : ℕ) := ((m:ℂ)-Lᶜ.card)*((L.card:ℂ)+1-m)

theorem sq_back (hl : Lᶜ.card ≤ m) (hr : m < L.card) :
    (rung L m:ℂ)^2 = below L (m+1) := by
  rw [rung_sq hl hr,below,Nat.cast_add,Nat.cast_one]; ring

theorem change_weight (L : Finset X) (m : ℕ) :
    below L m - above L m = (2:ℂ)*m - Fintype.card X := by
  have ht : ((Lᶜ.card:ℂ) + L.card) = Fintype.card X := by exact_mod_cast card_compl_add_card L
  rw [below,above,← ht]; ring

variable (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O')

include h hs k ks

set_option maxHeartbeats 1200000 in
theorem event_raiseY (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hy : O'ᶜ.card < O'.card) (kl : O'ᶜ.card ≤ n) (kr : n ≤ O'.card)
    (hm : UnitState g U M) (hn : UnitState g U N) (hp : UnitState f U P) (C : Matrix X Y ℂ) :
    star (population N P) ⬝ᵥ bracket (orientation g f U C) (riseY O') *ᵥ population M P =
      bond h k (hl.trans_lt hr) hy C * (rung L m:ℂ) * ((2:ℂ)*n - Fintype.card Y) := by
  let j := bond h k (hl.trans_lt hr) hy C
  let A := orientation g f U C
  have upY : star (population N P) ⬝ᵥ A *ᵥ riseY O' *ᵥ population M P =
      -j * (rung L m:ℂ) * above O' n := by
    rcases kr.eq_or_lt with e|e
    · rw [poleY_high k ks kl e hp M,mulVec_zero,dotProduct_zero]
      simp [above,e]
    have hq := k.unit (Nat.le_trans e (card_le_univ O'))
    rw [stepY_up k ks kl e hp hq M,mulVec_smul,dotProduct_smul,smul_eq_mul]
    change _ * event g f U C M _ N P = _
    rw [event_exact h hs k ks hl hr kl e hm hq hn hp,above,← rung_sq kl e]
    dsimp only [j]; ring
  have downY : star (population N P) ⬝ᵥ riseY O' *ᵥ A *ᵥ population M P =
      -j * (rung L m:ℂ) * below O' n := by
    rw [← inner_shift]
    rcases kl.eq_or_lt with e|e
    · rw [poleY_low k ks e.symm kr hp N,star_zero,zero_dotProduct]
      simp [below,← e]
    cases n with
    | zero => omega
    | succ i =>
      have hi : O'ᶜ.card ≤ i := by omega
      have hw := k.unit ((Nat.le_succ i).trans (kr.trans (card_le_univ _)))
      rw [stepY_down k ks hi kr hw hp N,star_smul,Complex.star_def,Complex.conj_ofReal,
        smul_dotProduct,smul_eq_mul]
      change _ * event g f U C M P N _ = _
      rw [event_exact h hs k ks hl hr hi kr hm hp hn hw,← sq_back hi kr]
      dsimp only [j]; ring
  change star (population N P) ⬝ᵥ (A * riseY O' - riseY O' * A) *ᵥ population M P = _
  rw [sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,upY,downY,← change_weight O']
  dsimp only [j]; ring


end Virtual

end Exciton
