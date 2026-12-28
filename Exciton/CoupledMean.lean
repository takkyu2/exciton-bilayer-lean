module

public import Exciton.CoupledHeat

/-! Normalized thermal expectations and the entropy cost for the shifted two-spin square. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

def average (A : Mat I) : Mat I →ₗ[ℝ] ℝ :=
  (massOf 1 A)⁻¹ • Thermal.mean A 1

theorem unit : Cut (1 : Mat I) := ⟨by simp [IsHermitian],one_mul _⟩

theorem average_eq (A B : Mat I) :
    average A B = (exp A * B).trace.re / (exp A).trace.re := by
  change (massOf 1 A)⁻¹ * massOf (1*B*1) A = _
  rw [one_mul,mul_one,massOf,massOf,mul_one,div_eq_inv_mul]

theorem normal (ha : 0 < (exp A).trace.re) : average A 1 = 1 := by
  rw [average_eq,mul_one,div_self ha.ne']

theorem positive (ha : A.IsHermitian) (hb : 0 ≤ B) : 0 ≤ average A B := by
  exact mul_nonneg (inv_nonneg.mpr (mass_ge unit ha)) (mean_ge ha unit hb)

theorem increasing (ha : A.IsHermitian) (hb : B ≤ D) : average A B ≤ average A D := by
  have ht := positive ha (sub_nonneg.mpr hb)
  rwa [map_sub,sub_nonneg] at ht

theorem gas_pos (hg : 0 ≤ g) (hv : 0 ≤ v) (hv' : v ≤ n) :
    0 < (exp (gas n v g)).trace.re := one_pos.trans_le (gas_floor hg hv hv')

theorem cost_estimate (hg : 0 < g) (hv : 0 ≤ v) (hv' : v ≤ n) :
    average (gas n v g) (cost n v) ≤ 2*Real.log (n+1:ℝ) / g := by
  have h := gas_floor hg.le hv hv'
  have hd : (Fintype.card (Pair n):ℝ) ≤ Real.exp (2*Real.log (n+1:ℝ)) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by positivity : 0 < (n:ℝ)+1)]
    simp [Pair,At]
  have he : 1 ≤ massOf 1 (gas n v g) := by rwa [massOf,mul_one]
  have hh := Thermal.entropy (gas_adj n v g) unit (Commute.one_right _) he hd
  have hx : -average (gas n v g) (gas n v g) ≤ 2*Real.log (n+1:ℝ) := by
    change -((massOf 1 (gas n v g))⁻¹ * _) ≤ _
    rw [← div_eq_inv_mul,← neg_div,div_le_iff₀ (one_pos.trans_le he)]
    exact hh
  have ht : average (gas n v g) (gas n v g) = -g * average (gas n v g) (cost n v) :=
    map_smul (average (gas n v g)) (-g) (cost n v)
  rw [ht,neg_mul,neg_neg,mul_comm] at hx
  exact (le_div_iff₀ hg).mpr hx

end Coupled

end Exciton
