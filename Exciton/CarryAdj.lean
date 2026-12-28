module

public import Exciton.CarryPart
public import Exciton.LocalCharge

/-! The positive insertion order is invariant under adjoints, even though the defining test multiplies only on the right. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Spread Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T A B : Mat (I × I)} {a b : ℝ} {z : ℂ}

omit [DecidableEq I] in
theorem back (h : Positive R) : Positive Rᴴ := by
  intro A
  have he := Virtual.conj_weak (h Aᴴ)
  rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,cross_adj,
    conjTranspose_conjTranspose,Matrix.trace_mul_comm] at he
  exact he

theorem Carrier.adjoint (h : Carrier A) : Carrier Aᴴ := by
  intro R g B
  have he := back (h _ ((back g).attach Bᴴ)) 1
  rw [cross_one,Matrix.mul_one,conjTranspose_mul,conjTranspose_mul,cross_adj,
    conjTranspose_conjTranspose,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    trace_mul_comm _ R,← Matrix.mul_assoc] at he
  exact he

theorem Part.adjoint (h : Part A B) : Part Aᴴ Bᴴ := by
  have he := h.2.adjoint
  rw [conjTranspose_sub] at he
  exact ⟨h.1.adjoint,he⟩

end Kraus

end Exciton
