module

public import Exciton.HeatRotated
public import Exciton.HeatUndo

/-! Approximation of the original unrotated Gibbs operator by the exact virtual spin heat kernel. -/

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

def heatLoss (γ : ℝ) (A B S : Mat I) (t β : ℝ) :=
  9 * heatError γ A B S t β + 18 * (|t| * ‖S‖) * Real.exp (budget A B S t β)

theorem original_heat [Nonempty I] [Nonempty J] (h : Gapped A W γ) (hb : Wᴴ * B * W = 0)
    (hs : S = rotor W (green h.adj) B)
    (ht : |t| * ‖S‖ ≤ 1) (hu : |t| * ‖B‖ ≤ γ/2) (hβ : 0 < β) :
    ‖exp ((-β) • (A + t • B)) -
      W * exp ((-β) • t^2 • (Wᴴ * (-(B * green h.adj * B)) * W)) * Wᴴ‖ ≤
        heatLoss γ A B S t β := by
  let X := exp ((-β) • (A + t • B))
  let Y := W * exp (bandHeat W A B S t β) * Wᴴ
  have hy : ‖Y‖ ≤ Real.exp (budget A B S t β) :=
    (frame_norm h.orth _).trans (Growth.norm (bandHeat_bound h.orth A B S t hβ)).exp_le
  have he := rotated_heat h hb hs ht hu hβ
  rw [turn_scale] at he
  have hl : ‖-(t • S)‖ ≤ 1 := by rwa [norm_neg,norm_smul,Real.norm_eq_abs]
  have hd := (turn_delta hl (actBy (t • S) X) Y).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  rw [invert_turn] at hd
  have hf := turn_linear hl Y
  rw [norm_neg,norm_smul,Real.norm_eq_abs] at hf
  have hY : Y = W * exp ((-β) • t^2 • (Wᴴ * (-(B * green h.adj * B)) * W)) * Wᴴ := by
    unfold Y
    rw [bandHeat,hs,h.second hb]
  rw [← hY]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add hd (hf.trans (mul_le_mul_of_nonneg_left hy (by positivity))))


end Virtual

end Exciton
