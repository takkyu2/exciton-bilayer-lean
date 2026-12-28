module

public import Exciton.ReservoirField
public import Exciton.HeatEntries

/-! From the row and column bounds on a nonnegative spin generator to its diagonal Boltzmann weights. -/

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

theorem bound_power (h : Bound A a) (k : ℕ) : Bound (A^k) (a^k) := by
  induction k with
  | zero => simpa using (Bound.one (I:=X))
  | succ k ih => rw [pow_succ,pow_succ]; exact ih.mul h

omit [DecidableEq X] in
theorem entry_bound (h : Bound A a) (i j : X) : ‖A i j‖ ≤ a :=
  (single_le_sum (f:=fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans (h.1 i)

theorem exp_entry_bound (h : Bound A a) (i j : X) : ‖exp A i j‖ ≤ Real.exp a := by
  let f := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have he := (expSeries_hasSum_exp (𝕂:=ℝ) A).map f.toAddMonoidHom f.continuous
  rw [Real.exp_eq_exp_ℝ]
  apply he.norm_le_of_bounded (expSeries_hasSum_exp (𝕂:=ℝ) a)
  intro k
  change ‖f (expSeries ℝ (Mat X) k (fun _ => A))‖ ≤ _
  rw [expSeries_apply_eq,expSeries_apply_eq]
  change ‖((k.factorial:ℝ)⁻¹ • A^k) i j‖ ≤ _
  rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ)⁻¹),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (entry_bound (bound_power h k) _ _) (by positivity)

theorem log_diag (h : Bound A a) (hp : ∀ i j, 0 ≤ A i j) (i : X) :
    |Real.log (exp A i i).re| ≤ a := by
  have hh := (Complex.le_def.mp (entry_diag hp i)).1
  rw [Complex.one_re] at hh
  rw [abs_of_nonneg (Real.log_nonneg hh),Real.log_le_iff_le_exp (zero_lt_one.trans_le hh)]
  exact (Complex.re_le_norm _).trans (exp_entry_bound h _ _)

end Reservoir

end Exciton
