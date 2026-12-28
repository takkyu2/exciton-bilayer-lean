module

public import Exciton.PlantRise

/-! The exact normalized ladder coefficients on product states. -/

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

theorem stepX_up (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (ha : UnitState g U M) (hb : UnitState g U N) (P : Mat (Fixed Y n)) :
    (riseX L) *ᵥ population M P =
    (rung L m:ℂ) • population N P := by
  rw [riseX_up,rung_up h hs hl hr ha hb,population_eq]
  funext i
  simp only [plant,weave,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem stepX_down (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m < L.card)
    (ha : UnitState g U M) (hb : UnitState g U N) (P : Mat (Fixed Y n)) :
    (riseX L)ᴴ *ᵥ population N P =
    (rung L m:ℂ) • population M P := by
  rw [riseX_down,rung_down h hs hl hr ha hb,population_eq]
  funext i
  simp only [plant,weave,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem stepY_up (h : Connected f U) (hs : Alternating f O')
    (hl : O'ᶜ.card ≤ n) (hr : n < O'.card)
    (ha : UnitState f U P) (hb : UnitState f U Q) (M : Mat (Fixed X m)) :
    (riseY O') *ᵥ population M P =
    (rung O' n:ℂ) • population M Q := by
  rw [riseY_up,rung_up h hs hl hr ha hb,population_eq]
  funext i
  simp only [plant,weave,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem stepY_down (h : Connected f U) (hs : Alternating f O')
    (hl : O'ᶜ.card ≤ n) (hr : n < O'.card)
    (ha : UnitState f U P) (hb : UnitState f U Q) (M : Mat (Fixed X m)) :
    (riseY O')ᴴ *ᵥ population M Q =
    (rung O' n:ℂ) • population M P := by
  rw [riseY_down,rung_down h hs hl hr ha hb,population_eq]
  funext i
  simp only [plant,weave,mulVec_smul,Pi.smul_apply,smul_eq_mul]
  ring



end Virtual

end Exciton
