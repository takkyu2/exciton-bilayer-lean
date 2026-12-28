module

public import Exciton.LogSpin
public import Exciton.DeskSingle

/-! Relabeling a matrix exponential commutes with restriction to a fixed total charge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

variable {Y J : Type} [Fintype Y] [DecidableEq Y] [Fintype J] [DecidableEq J]
    {H : Mat J}

def pull (e : Y ≃ J) := Matrix.reindexAlgEquiv ℂ ℂ e.symm

theorem pull_apply (e : Y ≃ J) (M : Mat J) (u v : Y) :
    pull e M u v = M (e u) (e v) := rfl

theorem pull_exp (e : Y ≃ J) (M : Mat J) : pull e (exp M) = exp (pull e M) :=
  map_exp (pull e) (pull e).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional _

theorem pull_real (e : Y ≃ J) (a : ℝ) (M : Mat J) :
    pull e (a • M) = a • pull e M := by ext; rfl

def fixedTrace (f : Y → ℝ) (a : ℝ) (M : Mat Y) :=
  ∑ y with f y = a, M y y

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] {U : ℝ}
    (D : Layout T Z U)

omit [Fintype Z] [DecidableEq Z] in
theorem physical (e : Y ≃ D.Config) (f : Y → ℝ) (c : ℝ)
    (he : ∀ y, f y = (D.filling (e y):ℝ) - c) (m : ℕ) (M : Mat D.Config) (x : ℝ) :
    D.spinZ m M x = (fixedTrace f (m-c) (exp ((-x) • pull e M))).re := by
  rw [Layout.spinZ,Layout.selected,Finset.sum_filter,
    ← e.sum_comp (fun u => if D.filling u = m then exp ((-x) • M) u u else 0),
    fixedTrace,Finset.sum_filter,← pull_real,← pull_exp]
  simp only [he,sub_left_inj,Nat.cast_inj,pull_apply]

end Desk

end Exciton
