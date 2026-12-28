module

public import Exciton.RotateBlock
public import Exciton.TurnBound

/-! The second-order compression with a norm error for finite amplitude and conserved symmetries. -/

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

omit [DecidableEq I] in
theorem iso_norm (h : Wᴴ * W = 1) : ‖W‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self W
  rw [h] at he
  rcases isEmpty_or_nonempty J with _|_
  · rw [Subsingleton.elim W 0,norm_zero]; norm_num
  rw [norm_one] at he
  nlinarith

theorem compress_norm (h : Wᴴ * W = 1) (A : Mat I) : ‖Wᴴ * A * W‖ ≤ ‖A‖ := by
  have ht := iso_norm h
  have ha : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  calc
    _ ≤ ‖Wᴴ * A‖ * ‖W‖ := l2_opNorm_mul ..
    _ ≤ ‖Wᴴ * A‖ := mul_le_of_le_one_right (norm_nonneg _) ht
    _ ≤ ‖Wᴴ‖ * ‖A‖ := l2_opNorm_mul ..
    _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) ha

theorem Gapped.compress [Nonempty I] (h : Gapped A W γ) (hb : Wᴴ * B * W = 0)
    {t : ℝ} (ht : |t| * ‖rotor W (green h.adj) B‖ ≤ 1) :
    ‖Wᴴ * actBy (t • rotor W (green h.adj) B) (A+t • B) * W -
      t^2 • (Wᴴ * (-(B * green h.adj * B)) * W)‖ ≤
      cubicBound (rotor W (green h.adj) B) A B * |t|^3 := by
  have he := (compress_norm h.orth _).trans (cubic A B ht)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_smul,Matrix.smul_mul,h.high_low,h.linear_left hb,
    smul_zero,zero_add,h.second hb] at he
  exact he

theorem rotor_commutes {D' : Mat I} (h : Gapped A W γ) (ha : Commute A D') (hb : Commute B D') :
    Commute (rotor W (green h.adj) B) D' := by
  have hg : Commute (green h.adj) D' := diagFun_commutes h.adj _ ha
  have hp : Commute (W*Wᴴ) D' := by
    have he := (Commute.one_left D').sub_left (hg.mul_left ha)
    rwa [h.green_id,sub_sub_cancel] at he
  exact ((hg.mul_left hb).mul_left hp).sub_left ((hp.mul_left hb).mul_left hg)


end Virtual

end Exciton
