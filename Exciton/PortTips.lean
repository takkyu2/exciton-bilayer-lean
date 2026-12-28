module

public import Exciton.PortSquare

/-! Two boundary tips between the same two mirror trees. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


def doubleTip (x y : X) : Mat X := Matrix.single x x 1 + Matrix.single y y 1

theorem doubleTip_bounds (g : Net X E) (x y : X) :
    weightAt g x ^ 2 + weightAt g y ^ 2 ≤ sizeSq (restricted g g (doubleTip x y)) ∧
    sizeSq (restricted g g (doubleTip x y)) ≤ 2*(weightAt g x ^ 2 + weightAt g y ^ 2) := by
  have he : restricted g g (doubleTip x y) = restricted g g (Matrix.single x x 1) +
      restricted g g (Matrix.single y y 1) := by
    rw [doubleTip,restricted,Matrix.mul_add,Matrix.add_mul]
    rfl
  rw [he]
  constructor
  · rw [sizeSq_add,cross_pair,one_size,one_size,← sq,← sq]
    exact le_add_of_nonneg_right (by positivity)
  exact (add_le _ _).trans (by rw [one_size,one_size,← sq,← sq])

omit [Fintype X] in
theorem double_align (L : Finset X) (x y : X) : Aligned L L (doubleTip x y) 1 := by
  refine ⟨fun i j => ?_,fun i j hn => ?_,one_mul _⟩
  · simp only [doubleTip,Matrix.add_apply,Matrix.single_apply]
    split <;> split <;> simp
  by_cases he : i = j
  · simp [he]
  exfalso
  apply hn
  have h (z : X) : ¬(z = i ∧ z = j) := fun ⟨a,b⟩ => he (a.symm.trans b)
  have h' (z : X) : ¬(i = z ∧ j = z) := fun ⟨a,b⟩ => he (a.trans b.symm)
  simp only [doubleTip,Matrix.add_apply,Matrix.single_apply,ite_eq_right (h _),add_zero]

end Fermi

end Exciton
