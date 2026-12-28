module

public import Exciton.MarkLaw
public import Exciton.Bounds

/-! A stable trace comparison for normalized observables without a lower bound on the microscopic trace. -/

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

def traceFactor (I : Type) [Fintype I] [DecidableEq I] := ‖(traceLinearMap I ℂ ℂ).toContinuousLinearMap‖

theorem trace_estimate (A : Mat I) : ‖A.trace‖ ≤ traceFactor I * ‖A‖ :=
  (traceLinearMap I ℂ ℂ).toContinuousLinearMap.le_opNorm A

def markLoss (B : Mat I) := traceFactor I * (1 + ‖B‖)

theorem markLoss_nonneg (B : Mat I) : 0 ≤ markLoss B := by
  unfold markLoss traceFactor
  positivity

theorem trace_cost {z : ℂ} (hz : ‖z‖ ≤ 1) (h : A.trace * z = (A * B).trace) (P : Mat I) :
    ‖P.trace * z - (P * B).trace‖ ≤ markLoss B * ‖A-P‖ := by
  have hi : P.trace * z - (P * B).trace = ((A-P)*B).trace - (A-P).trace*z := by
    rw [Matrix.sub_mul,trace_sub,trace_sub,← h]
    ring
  have hm : 0 ≤ traceFactor I := norm_nonneg _
  rw [hi]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  calc
    _ ≤ traceFactor I * (‖A-P‖*‖B‖) + (traceFactor I * ‖A-P‖) * 1 :=
      add_le_add ((trace_estimate _).trans (mul_le_mul_of_nonneg_left (norm_mul_le ..) hm))
        (mul_le_mul (trace_estimate _) hz (norm_nonneg _) (by positivity))
    _ = _ := by unfold markLoss; ring


end Virtual

end Exciton
