module

public import Exciton.Rotor

/-! Exact blocks of orders one and two of a local similarity transformation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

theorem Gapped.linear (h : Gapped A W γ) (hb : Wᴴ * B * W = 0) :
    linearTerm (rotor W (green h.adj) B) A B = (1-W*Wᴴ) * B * (1-W*Wᴴ) := by
  have hz : W*Wᴴ*B*(W*Wᴴ) = 0 := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc W,Matrix.mul_assoc W,hb,
      Matrix.mul_zero,Matrix.zero_mul]
  rw [linearTerm,h.rotor_cross]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,hz]
  abel

theorem Gapped.linear_right (h : Gapped A W γ) (hb : Wᴴ * B * W = 0) :
    linearTerm (rotor W (green h.adj) B) A B * W = 0 := by
  have hh : (1-W*Wᴴ) * W = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h.orth,Matrix.mul_one,sub_self]
  rw [h.linear hb,Matrix.mul_assoc,hh,Matrix.mul_zero]

theorem Gapped.linear_left (h : Gapped A W γ) (hb : Wᴴ * B * W = 0) :
    Wᴴ * linearTerm (rotor W (green h.adj) B) A B = 0 := by
  have hh : Wᴴ * (1-W*Wᴴ) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,h.orth,Matrix.one_mul,sub_self]
  rw [h.linear hb,← Matrix.mul_assoc,← Matrix.mul_assoc,hh,Matrix.zero_mul,Matrix.zero_mul]

theorem second_avg (S A B : Mat I) :
    secondTerm S A B = (1/2:ℝ) • (bracket S B + bracket S (linearTerm S A B)) := by
  rw [secondTerm,linearTerm,map_add]; module

theorem Gapped.second (h : Gapped A W γ) (hb : Wᴴ * B * W = 0) :
    Wᴴ * secondTerm (rotor W (green h.adj) B) A B * W =
    Wᴴ * (-(B * green h.adj * B)) * W := by
  let S := rotor W (green h.adj) B
  let D := linearTerm S A B
  have hz : Wᴴ * bracket S D * W = 0 := by
    change Wᴴ * (S*D-D*S) * W = 0
    rw [Matrix.mul_sub,← Matrix.mul_assoc Wᴴ D,h.linear_left hb,Matrix.zero_mul,sub_zero,
      Matrix.mul_assoc (Wᴴ) (S*D),Matrix.mul_assoc S,h.linear_right hb,Matrix.mul_zero,Matrix.mul_zero]
  have he : Wᴴ * bracket S B * W = -(Wᴴ * B * green h.adj * B * W) - Wᴴ * B * green h.adj * B * W := by
    change Wᴴ * (S*B-B*S) * W = _
    rw [Matrix.mul_sub,← Matrix.mul_assoc Wᴴ S,h.w_rotor,Matrix.sub_mul,
      Matrix.mul_assoc (Wᴴ) (B*S),Matrix.mul_assoc B,h.rotor_w]
    simp only [Matrix.mul_assoc,Matrix.neg_mul]
  rw [second_avg,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,hz,add_zero,he]
  simp only [Matrix.mul_assoc,Matrix.mul_neg,Matrix.neg_mul]
  module


end Virtual

end Exciton
