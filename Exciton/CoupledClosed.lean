module

public import Exciton.CoupledFlow
public import Exciton.CoupledSchwarz

/-! The two-spin heat trace with a closed imaginary-time contour and no net change in pair number. -/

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

variable {κ ε : ℝ}
open Fermi

namespace Zone
variable (h : Zone n v g κ)
include h

theorem closed (w : List Moment) (hw : signed w = 0) (hq : order w = 0) :
    ‖(exp (gas n v g) * raw n v g κ w).trace - amp v κ w • (exp (gas n v g)).trace‖ ≤
      (exp (gas n v g)).trace.re * (200 * 32^w.length * jitter n v g κ * (1+duration w)) := by
  have he := (rms_trace (gas_adj n v g) h.gas_positive
    (flight n v g κ w - target n v κ w)).trans
      (mul_le_mul_of_nonneg_left (h.flight_cost w) h.gas_positive.le)
  rw [Matrix.mul_sub,trace_sub,target,hq,wave_zero,Matrix.mul_smul,Matrix.mul_one,
    trace_smul] at he
  rwa [closed_time w hw]

end Zone

end Coupled

end Exciton
