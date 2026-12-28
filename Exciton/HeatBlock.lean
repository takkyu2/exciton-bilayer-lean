module

public import Exciton.HeatLow

/-! A full matrix-exponential bound in Hilbert norm, uniform in dimension and including complex parameters. -/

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

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

variable {H : Mat I}

def thermalCost (b : ℝ) := (1 + Real.exp b * b)^2

theorem Separated.thermal [Nonempty I] (hs : Separated H P Q a) (hb : ‖B‖ ≤ b) :
    ‖exp (H+B) - P * exp (P*B*P)‖ ≤ thermalCost b / a := by
  have hd := hs.leakage hb (t:=1) ⟨zero_le_one,le_rfl⟩
  rw [one_smul,one_mul] at hd
  have he : exp (H+B) - P * exp (P*B*P) =
      exp (H+B) * Q + (exp (H+B) * P - P * exp (P*B*P)) := by
    rw [← add_sub_assoc,← Matrix.mul_add,add_comm Q,hs.sum,Matrix.mul_one]
  rw [he]
  exact (norm_add_le ..).trans ((add_le_add
    (hd.trans (add_le_add (exp_small_inv hs.pos) le_rfl)) (hs.back hb)).trans
    (le_of_eq (by unfold thermalCost; ring)))

theorem frame_back (hw : Wᴴ * W = 1) (B : Mat I) :
    (W * Wᴴ) * exp ((W * Wᴴ) * B * (W * Wᴴ)) = W * exp (Wᴴ * B * W) * Wᴴ := by
  have ht : Through Wᴴ (Wᴴ * B * W) (W * Wᴴ * B * (W * Wᴴ)) := by
    rw [Through,← Matrix.mul_assoc Wᴴ (W * Wᴴ * B),← Matrix.mul_assoc Wᴴ,
      ← Matrix.mul_assoc Wᴴ,hw,Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc,← ht.exp,← Matrix.mul_assoc W]

theorem frame_norm (hw : Wᴴ * W = 1) (D : Mat J) :
    ‖W * D * Wᴴ‖ ≤ ‖D‖ := by
  have hl := iso_norm hw
  have hr : ‖Wᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  exact (l2_opNorm_mul ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hr).trans
    ((l2_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) hl)))

theorem frame_delta (hw : Wᴴ * W = 1) (D R : Mat J) :
    ‖W * D * Wᴴ - W * R * Wᴴ‖ ≤ ‖D - R‖ := by
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact frame_norm hw _

theorem thermal_frame [Nonempty I] [Nonempty J] (hw : Wᴴ * W = 1)
    (hs : Separated H (W * Wᴴ) Q a) (hb : ‖B‖ ≤ b) (hd : ‖D‖ ≤ b)
    (he : ‖Wᴴ * B * W - D‖ ≤ c) :
    ‖exp (H+B) - W * exp D * Wᴴ‖ ≤ thermalCost b / a + Real.exp b * c * Real.exp b := by
  have ht := hs.thermal hb
  rw [frame_back hw B] at ht
  have hn := (compress_norm hw B).trans hb
  have hx := growth_lipschitz (Growth.norm hn) (Growth.norm hd) ((norm_nonneg _).trans hb)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ht ((frame_delta hw ..).trans (hx.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
        (Real.exp_pos _).le))))


end Virtual

end Exciton
