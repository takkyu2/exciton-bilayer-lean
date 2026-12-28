module

public import Exciton.DeskSector
public import Exciton.DeskPair
public import Exciton.TurnEigen

/-! Uniform scalar and complex chemical tilt at a fixed canonical number. No thermodynamic-limit argument. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

open Magnet
variable {M : Mat I} {f : I → ℝ}

def field (f : I → ℝ) (t : ℂ) := diagonal (fun i => t * (f i:ℂ))

theorem field_comm (hm : Conserves f M) (t : ℂ) : Commute (field f t) M := by
  change field f t * M = M * field f t
  ext i j
  rw [field,diagonal_mul,mul_diagonal]
  by_cases hi : M i j = 0
  · simp [hi]
  rw [hm i j hi,mul_comm]

theorem fixed_shift (hm : Conserves f M) (t : ℂ) (q : ℝ) :
    fixedTrace f q (exp (M + field f t)) =
    Complex.exp (t*q) * fixedTrace f q (exp M) := by
  rw [Matrix.exp_add_of_commute _ _ (field_comm hm t).symm,field,Cold.exp_entries,
    fixedTrace,fixedTrace,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j hj
  rw [mul_diagonal,(mem_filter.mp hj).2,mul_comm]

theorem fixed_scalar (f : I → ℝ) (q : ℝ) (a : ℂ) (M : Mat I) :
    fixedTrace f q (exp (a • 1 + M)) = Complex.exp a * fixedTrace f q (exp M) := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left M).smul_left _),
    Ribbon.exp_scalar,Matrix.smul_mul,Matrix.one_mul,fixedTrace,fixedTrace,Finset.mul_sum]
  exact sum_congr rfl fun i _ => rfl

omit [(i : I) → Fintype (X i)] in
theorem total_field (f : (i : I) → X i → ℝ) (t : ℂ) :
    field (fun σ : Word X => ∑ i, f i (σ i)) t =
    sumLocal (fun i => field (f i) t) := by
  unfold field
  rw [sum_diag]
  simp [Complex.ofReal_sum,Finset.mul_sum]

theorem sum_both (A B : (i : I) → Mat (X i)) :
    sumLocal (fun i => A i + B i) = sumLocal A + sumLocal B := by
  simp only [sumLocal,insert_add,Finset.sum_add_distrib]

omit [(i : I) → Fintype (X i)] in
theorem sum_scale (A : (i : I) → Mat (X i)) (x : ℝ) :
    sumLocal (fun i => x • A i) = x • sumLocal A := by
  simp only [sumLocal,insert_smul,Finset.smul_sum]

end Desk

end Exciton
