module

public import Exciton.PlantStep

/-! Moving a transfer matrix element one step along either spin ladder. -/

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

theorem slideX (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m+1 < L.card)
    {T : Mat (Fixed X (m+2))}
    (hm : UnitState g U M) (hn : UnitState g U N) (ht : UnitState g U T)
    (f : Net Y R) (C : Matrix X Y ℂ) (P : Mat (Fixed Y n)) (Q : Mat (Fixed Y (n+1))) :
    (rung L (m+1):ℂ) * event g f U C M Q N P =
      (rung L m:ℂ) * event g f U C N Q T P := by
  have he := inner_shift (R := riseX L) (w := population T P)
    (u := orientation g f U C *ᵥ population M Q)
  rw [stepX_down h hs (hl.trans (Nat.le_succ _)) hr hn ht P,mulVec_mulVec,
    ← (orient_X hs f U C).eq,← mulVec_mulVec,stepX_up h hs hl (by omega) hm hn Q,
    star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,mulVec_smul,
    dotProduct_smul] at he
  exact he

theorem slideY (k : Connected f U) (ks : Alternating f O')
    (kl : O'ᶜ.card ≤ n) (kr : n+1 < O'.card)
    {T : Mat (Fixed Y (n+2))}
    (hp : UnitState f U P) (hq : UnitState f U Q) (ht : UnitState f U T)
    (g : Net X E) (C : Matrix X Y ℂ) (M : Mat (Fixed X m)) (N : Mat (Fixed X (m+1))) :
    (rung O' (n+1):ℂ) * event g f U C M Q N P =
      (rung O' n:ℂ) * event g f U C M T N Q := by
  have he := inner_swap (R := riseY O') (u := population N P)
    (w := orientation g f U C *ᵥ population M T)
  rw [stepY_up k ks kl (by omega) hp hq N,mulVec_mulVec,
    ← (orient_Y g ks U C).eq,← mulVec_mulVec,stepY_down k ks (kl.trans (Nat.le_succ _)) kr hq ht M,
    star_smul,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,mulVec_smul,
    dotProduct_smul] at he
  exact he.symm


end Virtual

end Exciton
