module

public import Exciton.ReservoirTower
public import Exciton.ReservoirComponent
public import Exciton.ReservoirTransform

/-! Identification of both number transforms with heat traces of the finite spin systems. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

open Coupled Virtual
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X}

variable (α β : E → X)

theorem piece_field (hb : 0 ≤ b) (t : ℝ) (z : ℂ) :
    (piece α β b).field t z = (exp (generator α β b) *
      diagonal (fun p => Complex.exp (((t:ℂ)+z) * ordinate (X:=X) p))).trace := by
  have ht (i : Finset X) : (Real.exp (Real.log (exp (generator α β b) i i).re):ℂ) =
      exp (generator α β b) i i := by
    obtain ⟨hu,hi⟩ := Complex.le_def.mp (entry_diag (generator_ge α β hb) i)
    rw [Complex.one_re] at hu
    rw [Real.exp_log (zero_lt_one.trans_le hu)]
    exact Complex.ext rfl (by simpa using hi)
  rw [Data.field,trace]
  change (∑ i : Finset X, (Real.exp (Real.log (exp (generator α β b) i i).re +
    t*ordinate i):ℂ) * Complex.exp (z * ordinate i)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply,mul_diagonal,Real.exp_add,Complex.ofReal_mul,ht,Complex.ofReal_exp,
    Complex.ofReal_mul,add_mul,Complex.exp_add,mul_assoc]

theorem tower_field (n : ℕ) (g t : ℝ) (z : ℂ) :
    (tower n g).field t z = (exp (tilted n (-g:ℝ) ((t:ℂ)+z))).trace := by
  rw [spin_sum,← tower_sum,Data.field]
  change (∑ i : Level n, (Real.exp (-g * cost i + t * state i):ℂ) * Complex.exp (z*state i)) = _
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_exp,← Complex.exp_add,Coupled.weight,cost,state]
  congr 1
  push_cast
  ring

end Reservoir

end Exciton
