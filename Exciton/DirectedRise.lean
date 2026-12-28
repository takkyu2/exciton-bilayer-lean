module

public import Exciton.UnionRaise

/-! Directed hopping preserves one raising and one lowering operator. -/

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

theorem bridge_fields (C : Matrix X Y ℂ) :
    bridge C = ∑ x, ∑ y, C x y • (fields X Y (.inl x) * (fields X Y (.inr y))ᴴ) := by
  simp only [bridge,fields,Sum.elim_inl,Sum.elim_inr,conjTranspose_kronecker,
    parity_adj,bit_adj,Bool.not_true]

theorem lift_adj {I : Type} [DecidableEq I] (A : Mat I) :
    (liftField A)ᴴ = liftField Aᴴ := by simp only [liftField,conjTranspose_add,channel_adjoint,
      conjTranspose_one]

theorem riseX_eq (L : Finset X) :
    riseX L = ∑ x, color L x • channel (fields X Y (.inl x)) (fields X Y (.inl x)) := by
  simp [riseX,stateSum,Fintype.sum_sum_type,toneX]

theorem riseY_eq (O' : Finset Y) :
    riseY O' = ∑ y, color O' y • channel (fields X Y (.inr y)) (fields X Y (.inr y)) := by
  simp [riseY,stateSum,Fintype.sum_sum_type,toneY]

theorem commute_X (L : Finset X) (C : Matrix X Y ℂ) :
    Commute (liftField (bridge C)) (riseX L) := by
  rw [riseX_eq]
  symm
  apply commSum
  intro z
  apply Commute.smul_left
  symm
  apply commute_lift
  rw [bridge_fields]
  exact commSum fun x => commSum fun y => (show
    Commute (fields X Y (.inl x) * (fields X Y (.inr y))ᴴ) (fields X Y (.inl z)) from
    sub_eq_zero.mp (((fields_car X Y).move _ _ _).trans (ite_eq_right (by simp)))).smul_left _

theorem commute_Y (O' : Finset Y) (C : Matrix X Y ℂ) :
    Commute (liftField (bridge C))ᴴ (riseY O') := by
  rw [riseY_eq,lift_adj]
  symm
  apply commSum
  intro z
  apply Commute.smul_left
  symm
  apply commute_lift
  simp only [bridge_fields,conjTranspose_sum,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose]
  exact commSum fun y => commSum fun x => (show
    Commute (fields X Y (.inr x) * (fields X Y (.inl y))ᴴ) (fields X Y (.inr z)) from
    sub_eq_zero.mp (((fields_car X Y).move _ _ _).trans (ite_eq_right (by simp)))).smul_left _

theorem orient_X (hs : Alternating g L) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :
    Commute (orientation g f U C) (riseX L) :=
  (((commute_X L C).mul_left (commute_greenX hs f U)).mul_left (commute_X L C)).neg_left

theorem orient_Y (g : Net X E) (ks : Alternating f O') (U : ℝ) (C : Matrix X Y ℂ) :
    Commute (orientation g f U C) (riseY O')ᴴ := by
  have hp := commAdj (commute_Y O' C)
  rw [conjTranspose_conjTranspose] at hp
  have ht : Commute (unionH g f U) (riseY O')ᴴ := by
    have he := commAdj (commute_union (g:=g) (f:=f) U (toneY O')
      (fun _ => add_zero 0) (fun i => eq_neg_iff_add_eq_zero.mp (ks i)))
    rw [(unionH_hermitian ..).eq] at he
    exact he
  exact ((hp.mul_left (diagFun_commutes (unionH_hermitian g f U) (·⁻¹) ht)).mul_left hp).neg_left


end Virtual

end Exciton
