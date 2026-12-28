module

public import Exciton.WeavePart

/-! Embedding of the spin algebra and exact partial spin programs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Desk Filter Topology
open scoped Kronecker
variable {T Z I : Type} [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {j : Z → T} {s r : Finset T} {B C : Finset I} {M N : Mat (Fock Z)}
    {V W : (i : I) → Mat (X i)}
    {H K J L : Mat (Fock Z × Word X)}

namespace Partitioned

variable {Y : Type} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
theorem spin_mul (M N : Mat Y) : outerCopy (Fock Z) (M*N) =
    outerCopy (Fock Z) M * outerCopy (Fock Z) N := by
  change (1:Mat (Fock Z)) ⊗ₖ (M*N) = ((1:Mat (Fock Z)) ⊗ₖ M) * ((1:Mat (Fock Z)) ⊗ₖ N)
  rw [← mul_kronecker_mul,Matrix.one_mul]

def liftSpin (Z : Type) [Fintype Z] [DecidableEq Z] : Mat Y →ₐ[ℂ] Mat (Fock Z × Y) where
  toFun := outerCopy (Fock Z)
  map_zero' := map_zero _
  map_one' := one_kronecker_one
  map_add' := map_add _
  map_mul' := spin_mul
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,map_smul]
    rw [show outerCopy (Fock Z) (1:Mat Y) = 1 from one_kronecker_one]

open scoped Matrix.Norms.Operator in
theorem spin_heat (M : Mat Y) :
    outerCopy (Fock Z) (exp M) = exp (outerCopy (Fock Z) M) :=
  map_exp (liftSpin Z) (liftSpin Z).toLinearMap.continuous_of_finiteDimensional M

variable {E : Type}

theorem slice_chain (B : Finset I) (V : ∀ i, Mat (X i)) (l : List E)
    (u : E → ℝ) (A : E → ∀ i, Mat (X i)) :
    Passage.chain l u (fun a => outerCopy (Fock Z) (slice B (A a)))
      (outerCopy (Fock Z) (onsite B V)) =
        outerCopy (Fock Z) (slice B (fun i => Passage.chain l u (fun a => A a i) (V i))) := by
  induction l with
  | nil =>
    simp only [Passage.nil,slice_one]
    exact one_kronecker_one.symm
  | cons a l ih =>
    rw [Passage.cons,ih,← (outerCopy (Fock Z)).map_smul_of_tower,← spin_heat,onsite_heat,
      ← spin_mul,← spin_mul]
    simp only [Passage.cons,slice_mul]

omit [DecidableEq Y] in
theorem mean_spin (V : Mat Y) :
    meanTrace (outerCopy (Fock Z) V) = meanTrace V := by
  change meanTrace ((1:Mat (Fock Z)) ⊗ₖ V) = _
  rw [paired_mean,mean_one,one_mul]

end Partitioned

end Embed.Layout

end Exciton
