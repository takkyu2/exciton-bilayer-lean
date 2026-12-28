module

public import Exciton.Guard

/-! High and mixed bounds with the high-sector part separated from the cubic error. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
open scoped MatrixOrder

theorem Cut.high (h : Cut P) (ha : ‖A‖ ≤ a) :
    Guard (P*A*P) (a • P) := by
  have he := (Guard.norm ha).sandwich h.adj
  rwa [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,h.square] at he

theorem Cut.mixed_cost (h : Cut P) (ha : ‖A‖ ≤ a) (ht : |t| ≤ 1) :
    Guard (t^2 • (A-P*A*P)) ((3*a*|t|) • (1-P) + (3*a*|t|^3) • (1:Mat I)) := by
  have he := ((Guard.norm (h.mixed_norm ht ha)).sandwich (h.screen_adj t)).scale t
  rw [h.screen_mix,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,h.screen_square,
    smul_smul,sq t,smul_smul,smul_add,smul_smul] at he
  have h₁ : |t| * (3*a) = 3*a*|t| := by ring
  have h₂ : 3*a*|t| * (t*t) = 3*a*|t|^3 := by
    rw [show t*t = |t|^2 by rw [sq_abs,sq]]; ring
  rw [h₁,h₂] at he
  rw [sq]
  have hn : 0 ≤ a := (norm_nonneg _).trans ha
  exact he.expand (add_le_add le_rfl (smul_le_smul_of_nonneg_left h.le (by positivity)))


end Circuit

end Exciton
