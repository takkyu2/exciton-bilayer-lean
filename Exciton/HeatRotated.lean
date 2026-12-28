module

public import Exciton.HeatSplit

/-! An explicit finite-temperature estimate after block rotation, with no cutoff in excited states. -/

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

variable {β : ℝ}

def bandHeat (W : Matrix I J ℂ) (A B S : Mat I) (t β : ℝ) :=
  (-β) • t^2 • (Wᴴ * secondTerm S A B * W)

theorem cubicCost_pos (S A B : Mat I) : 0 ≤ cubicBound S A B := by
  unfold cubicBound
  positivity

theorem bandHeat_bound (hw : Wᴴ * W = 1) (A B S : Mat I) (t : ℝ) (hβ : 0 < β) :
    ‖bandHeat W A B S t β‖ ≤ budget A B S t β := by
  rw [bandHeat,budget,norm_smul,norm_neg,Real.norm_of_nonneg hβ.le,norm_smul,
    Real.norm_of_nonneg (sq_nonneg _)]
  have hp := cubicCost_pos S A B
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (compress_norm hw _) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))) hβ.le

theorem bandHeat_diff [Nonempty I] (hw : Wᴴ * W = 1) (A B : Mat I)
    (ht : |t| * ‖S‖ ≤ 1) (hβ : 0 < β) :
    ‖Wᴴ * remnant A B S t β * W - bandHeat W A B S t β‖ ≤
      β * (cubicBound S A B * |t|^3) := by
  have he := (compress_norm hw _).trans (cubic A B ht)
  rw [remnant,bandHeat,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,norm_smul,norm_neg,
    Real.norm_of_nonneg hβ.le,← Matrix.smul_mul,← Matrix.mul_smul,← Matrix.sub_mul,
    ← Matrix.mul_sub,sub_sub]
  exact mul_le_mul_of_nonneg_left he hβ.le

def heatError (γ : ℝ) (A B S : Mat I) (t β : ℝ) :=
  let b := budget A B S t β
  thermalCost b / (β*(γ/2)) + Real.exp b * (β * (cubicBound S A B * |t|^3)) * Real.exp b

theorem rotated_heat [Nonempty I] [Nonempty J] (h : Gapped A W γ) (hb : Wᴴ * B * W = 0)
    (hs : S = rotor W (green h.adj) B)
    (ht : |t| * ‖S‖ ≤ 1) (hu : |t| * ‖B‖ ≤ γ/2) (hβ : 0 < β) :
    ‖exp ((-β) • actBy (t • S) (A + t • B)) -
        W * exp (bandHeat W A B S t β) * Wᴴ‖ ≤ heatError γ A B S t β := by
  have hh := h.high (show ‖t • B‖ ≤ γ/2 by rwa [norm_smul,Real.norm_eq_abs]) hβ
  have he := thermal_frame h.orth hh (remnant_le A B ht hβ)
    (bandHeat_bound h.orth A B S t hβ) (bandHeat_diff h.orth A B ht hβ)
  have hid : highHeat W A (t • B) β + remnant A B S t β =
      (-β) • actBy (t • S) (A+t • B) := by
    rw [highHeat,remnant,← smul_add,hs,h.linear hb,outside,Matrix.mul_smul,Matrix.smul_mul,
      add_comm,sub_add_cancel]
  rw [hid] at he
  exact he


end Virtual

end Exciton
