module

public import Exciton.Plant

/-! The two ambient ladders exactly restrict to the particle-number ladders. -/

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

theorem riseX_up (L : Finset X) (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    (riseX L) *ᵥ population M P =
    weave (plant ((up m L) *ᵥ flat M)) (plant (flat P)) := by
  simp only [riseX_eq,population,dockPair,fields,Sum.elim_inl,
    sum_mulVec,smul_mulVec]
  simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul,Matrix.one_mul]
  simp only [separate,plant_up]
  funext i
  simp only [up,raise,
    sum_mulVec,smul_mulVec,weave,plant,mulVec_sum,mulVec_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by ring

theorem riseX_down (L : Finset X) (N : Mat (Fixed X (m+1))) (P : Mat (Fixed Y n)) :
    (riseX L)ᴴ *ᵥ population N P =
    weave (plant ((up m L)ᴴ *ᵥ flat N)) (plant (flat P)) := by
  simp only [riseX_eq,population,dockPair,fields,Sum.elim_inl,
    conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,channel_adjoint,
    conjTranspose_kronecker,conjTranspose_one,bit_adj,Bool.not_true,
    sum_mulVec,smul_mulVec]
  simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul,Matrix.one_mul]
  simp only [separate,plant_down]
  funext i
  simp only [up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,
    sum_mulVec,smul_mulVec,weave,plant,mulVec_sum,mulVec_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by ring

theorem riseY_up (O' : Finset Y) (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    (riseY O') *ᵥ population M P =
    weave (plant (flat M)) (plant ((up n O') *ᵥ flat P)) := by
  simp only [riseY_eq,population,dockPair,fields,Sum.elim_inr,
    sum_mulVec,smul_mulVec]
  simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul]
  simp only [separate,plant_sign,plant_up]
  funext i
  simp only [up,raise,
    sum_mulVec,smul_mulVec,weave,plant,mulVec_sum,mulVec_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem riseY_down (O' : Finset Y) (M : Mat (Fixed X m)) (Q : Mat (Fixed Y (n+1))) :
    (riseY O')ᴴ *ᵥ population M Q =
    weave (plant (flat M)) (plant ((up n O')ᴴ *ᵥ flat Q)) := by
  simp only [riseY_eq,population,dockPair,fields,Sum.elim_inr,
    conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,channel_adjoint,
    conjTranspose_kronecker,parity_adj,bit_adj,Bool.not_true,
    sum_mulVec,smul_mulVec]
  simp only [mulVec_mulVec,channel_mul,← mul_kronecker_mul]
  simp only [separate,plant_sign,plant_down]
  funext i
  simp only [up,raise,conjTranspose_sum,conjTranspose_smul,Complex.star_def,color_bar,
    sum_mulVec,smul_mulVec,weave,plant,mulVec_sum,mulVec_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring



end Virtual

end Exciton
