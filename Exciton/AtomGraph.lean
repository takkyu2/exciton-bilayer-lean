module

public import Exciton.AtomLink

/-! Exact reservoir heat generator including every singleton contact in any box. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atom
set_option synthInstance.maxSize 512

open Torus Magnet Cold Embed Spread Weak Virtual
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {E R : Type} [Fintype E] [Fintype R] {g : Net Unit E} {f : Net Unit R} {U : ℝ}
  {n m : ℕ}

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D]

def total (h : Connected g U) (k : Connected f U) (α β : D → X) :=
  ∑ i, operator h k (α i) (β i)

omit [Fintype X] in
theorem generator_eq (h : Connected g U) (k : Connected f U) (α β : D → X) (b : ℝ) :
    (-b*U) • total h k α β = Reservoir.generator α β b := by
  have hu := h.repels
  simp only [total,link_exact,← Finset.smul_sum,Reservoir.generator,← Complex.coe_smul]
  rw [smul_smul]
  have hh : ((-b*U:ℝ):ℂ) * -(2/(U:ℂ)) = ((2*b:ℝ):ℂ) := by
    push_cast
    have hn : (U:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    field_simp
  rw [hh]

end Atom

end Exciton
