module

public import Exciton.SpinBond

/-! The top and bottom of each ambient ladder, including an empty minority sublattice. -/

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

theorem dock_vac (x : X) : bit x false * dock (X:=X) 0 = 0 := by
  ext s t
  rw [Matrix.mul_apply]
  simp only [dock,of_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,Matrix.zero_apply]
  by_contra hn
  have he : bit x true t.val s ≠ 0 := by
    rw [show bit x true = (bit x false)ᴴ by simp,conjTranspose_apply]
    simpa using hn
  have := (inc_support he).2.2
  rw [t.property] at this
  omega

theorem poleX_high (h : Connected g U) (hs : Alternating g L)
    (hl : Lᶜ.card ≤ m) (hr : m = L.card)
    (ha : UnitState g U M) (P : Mat (Fixed Y n)) :
    riseX L *ᵥ population M P = 0 := by
  rw [riseX_up,top_weight h hs hl hr.ge (hr.le.trans (card_le_univ _)) ha.first]
  funext i; simp [weave,plant]

theorem poleX_low (h : Connected g U) (hs : Alternating g L)
    (hl : m = Lᶜ.card) (hr : m ≤ L.card)
    (ha : UnitState g U M) (P : Mat (Fixed Y n)) :
    (riseX L)ᴴ *ᵥ population M P = 0 := by
  cases m with
  | succ j =>
    rw [riseX_down,bottom_weight h hs (by omega) hr ha.first]
    funext i; simp [weave,plant]
  | zero =>
    simp only [riseX_eq,population,dockPair,fields,Sum.elim_inl,
      conjTranspose_sum,conjTranspose_smul,channel_adjoint,
      conjTranspose_kronecker,conjTranspose_one,bit_adj,Bool.not_true,
      sum_mulVec,smul_mulVec]
    simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul,dock_vac]
    simp [channel]

theorem poleY_high (h : Connected f U) (hs : Alternating f O')
    (hl : O'ᶜ.card ≤ n) (hr : n = O'.card)
    (ha : UnitState f U P) (M : Mat (Fixed X m)) :
    riseY O' *ᵥ population M P = 0 := by
  rw [riseY_up,top_weight h hs hl hr.ge (hr.le.trans (card_le_univ _)) ha.first]
  funext i; simp [weave,plant]

theorem poleY_low (h : Connected f U) (hs : Alternating f O')
    (hl : n = O'ᶜ.card) (hr : n ≤ O'.card)
    (ha : UnitState f U P) (M : Mat (Fixed X m)) :
    (riseY O')ᴴ *ᵥ population M P = 0 := by
  cases n with
  | succ j =>
    rw [riseY_down,bottom_weight h hs (by omega) hr ha.first]
    funext i; simp [weave,plant]
  | zero =>
    simp only [riseY_eq,population,dockPair,fields,Sum.elim_inr,
      conjTranspose_sum,conjTranspose_smul,channel_adjoint,
      conjTranspose_kronecker,parity_adj,bit_adj,Bool.not_true,
      sum_mulVec,smul_mulVec]
    simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul,dock_vac]
    simp [channel]



end Virtual

end Exciton
