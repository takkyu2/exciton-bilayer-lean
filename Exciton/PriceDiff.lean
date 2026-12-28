module

public import Exciton.EventLower
public import Exciton.ReturnSym

/-! Both single steps of the diagonal energy have the Heisenberg slope. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

set_option maxHeartbeats 750000
open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}

variable {δ : ℝ}

def price (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ)
    (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :=
  star (population M P) ⬝ᵥ returns g f U C *ᵥ population M P

variable (h : Connected g U) (hs : Alternating g L)
    (k : Connected f U) (ks : Alternating f O') (hc : Aligned L O' C δ)
include h hs k ks hc

theorem price_X (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (hy : O'ᶜ.card < O'.card) (kl : O'ᶜ.card ≤ n) (kr : n ≤ O'.card)
    (hm : UnitState g U M) (hn : UnitState g U N) (hp : UnitState f U P) :
    price g f U C N P - price g f U C M P =
      δ * bond h k (hl.trans_lt hr) hy C * ((2:ℂ)*n - Fintype.card Y) := by
  have ht := congrArg (fun A => star (population N P) ⬝ᵥ A *ᵥ population M P)
    (returns_X hs ks U hc)
  rw [← Complex.coe_smul,smul_mulVec,dotProduct_smul,smul_eq_mul,
    event_raiseY h hs k ks hl hr hy kl kr hm hn hp C] at ht
  have hb (A B : Mat (Both X Y)) : bracket A B = A * B - B * A := rfl
  rw [hb,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,← inner_shift (R := riseX L),
    stepX_up h hs hl hr hm hn P,stepX_down h hs hl hr hm hn P,star_smul,
    Complex.star_def,Complex.conj_ofReal,smul_dotProduct,mulVec_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_sub] at ht
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rung_pos hl hr).ne')
  unfold price
  rw [ht]
  ring

theorem price_Y (hx : Lᶜ.card < L.card) (hl : Lᶜ.card ≤ m) (hr : m ≤ L.card)
    (kl : O'ᶜ.card ≤ n) (kr : n < O'.card)
    (hm : UnitState g U M) (hp : UnitState f U P) (hq : UnitState f U Q) :
    price g f U C M Q - price g f U C M P =
      δ * bond h k hx (kl.trans_lt kr) C * ((2:ℂ)*m - Fintype.card X) := by
  have ht := congrArg (fun A => star (population M P) ⬝ᵥ A *ᵥ population M Q)
    (returns_Y hs ks U hc)
  rw [← Complex.coe_smul,smul_mulVec,dotProduct_smul,smul_eq_mul,
    event_lowerX h hs k ks hx hl hr kl kr hm hp hq C] at ht
  have hb (A B : Mat (Both X Y)) : bracket A B = A * B - B * A := rfl
  rw [hb,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,← inner_swap (R := riseY O'),
    stepY_up k ks kl kr hp hq M,stepY_down k ks kl kr hp hq M,star_smul,
    Complex.star_def,Complex.conj_ofReal,smul_dotProduct,mulVec_smul,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,← mul_sub] at ht
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (rung_pos kl kr).ne')
  unfold price
  rw [← neg_sub,mul_neg,ht]
  ring


end Virtual

end Exciton
