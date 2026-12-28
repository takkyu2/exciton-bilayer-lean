module

public import Exciton.HeatOriginal

/-! Constants independent of the weak amplitude at fixed scaled inverse temperature. -/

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

def budgetCap (A B S : Mat I) (b : ℝ) :=
  b * (‖secondTerm S A B‖ + cubicBound S A B)

def linearLoss (γ : ℝ) (A B S : Mat I) (b : ℝ) :=
  let M := budgetCap A B S b
  9 * (thermalCost M / (b*(γ/2)) + Real.exp M * (b * cubicBound S A B) * Real.exp M) +
    18 * ‖S‖ * Real.exp M

theorem scale_cube (he : β*t^2 = b) (a : ℝ) : β*(a*|t|^3) = b*a*|t| := by
  rw [pow_succ,sq_abs,← he]; ring

theorem budget_cap (A B S : Mat I) (he : β*t^2 = b) (hb : 0 < b) (ht : |t| ≤ 1) :
    budget A B S t β ≤ budgetCap A B S b := by
  rw [budget,mul_add,← mul_assoc,he,scale_cube he,budgetCap,mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_right
    (mul_nonneg hb.le (cubicCost_pos ..)) ht)

theorem heat_linear (A B S : Mat I) (hγ : 0 < γ)
    (he : β*t^2 = b) (hb : 0 < b) (hβ : 0 < β) (ht : |t| ≤ 1) :
    heatLoss γ A B S t β ≤ linearLoss γ A B S b * |t| := by
  let M := budgetCap A B S b
  let m := budget A B S t β
  have hx : m ≤ M := budget_cap A B S he hb ht
  have hc := cubicCost_pos S A B
  have hp : 0 ≤ m := by unfold m budget; positivity
  have hM := hp.trans hx
  have hT : thermalCost m ≤ thermalCost M := by
    unfold thermalCost
    gcongr
  have h1 : thermalCost m / (β*(γ/2)) ≤ thermalCost M / (b*(γ/2)) * |t| := by
    have hs : t^2 ≤ |t| := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    calc
      _ ≤ thermalCost M / (β*(γ/2)) := by gcongr
      _ = thermalCost M / (b*(γ/2)) * t^2 := by
        have ht' : t ≠ 0 := by intro h; simp [h] at he; exact hb.ne he
        rw [← he]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by unfold thermalCost; positivity)
  have h2 : Real.exp m * (β * (cubicBound S A B * |t|^3)) * Real.exp m ≤
      Real.exp M * (b * cubicBound S A B) * Real.exp M * |t| := by
    rw [scale_cube he,← mul_assoc (Real.exp m),mul_right_comm _ |t|]
    gcongr
  have h3 : 18 * (|t| * ‖S‖) * Real.exp m ≤ 18 * ‖S‖ * Real.exp M * |t| := by
    rw [mul_comm |t|,← mul_assoc,mul_right_comm _ |t|]
    gcongr
  unfold heatLoss heatError linearLoss
  dsimp only
  rw [add_mul,mul_assoc (9:ℝ),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)) h3


end Virtual

end Exciton
