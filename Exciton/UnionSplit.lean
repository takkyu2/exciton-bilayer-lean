module

public import Exciton.JointFields

/-! The exact centered two-component operator as hopping, charge and scalar terms. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def linksOf (g : Net X E) :=
  ∑ i, (g.amp i) • (singleHop (g.dst i) (g.src i) + singleHop (g.src i) (g.dst i))

def chargeBase (g : Net X E) (U : ℝ) := bottom (atHalf_hermitian g U)/2

theorem large_eq (g : Net X E) (U : ℝ) : largePart g U =
    (U/2) • Magnet.mass X - linksOf g - chargeBase g U • 1 := by
  simp only [largePart,Magnet.drive,chargeBase,linksOf,oneWay,conjTranspose_sum,
    conjTranspose_smul,singleHop_adj,star_trivial,smul_add,sum_add_distrib,neg_sub]

theorem probes_sum (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] :
    ∑ i, allProbes X Y i = Magnet.mass X ⊗ₖ 1 + 1 ⊗ₖ Magnet.mass Y := by
  simp only [allProbes,together,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    supportProbe,Magnet.mass,kron_sum_left,kron_sum_right]

theorem combined_eq (g : Net X E) (f : Net Y R) (U : ℝ) :
    combined g f U = (U/2) • (∑ i, allProbes X Y i) -
      (linksOf g ⊗ₖ 1 + 1 ⊗ₖ linksOf f) - (chargeBase g U + chargeBase f U) • 1 := by
  have h (A B : Mat (Finset X)) (Q : Mat (Finset Y)) :
      (A-B) ⊗ₖ Q = A ⊗ₖ Q - B ⊗ₖ Q := by ext; exact sub_mul ..
  rw [combined,tandem,large_eq,large_eq,probes_sum]
  simp only [h,kron_sub_right,smul_kronecker,kronecker_smul,one_kronecker_one,add_smul,smul_add]
  abel

theorem unionH_eq (g : Net X E) (f : Net Y R) (U : ℝ) :
    unionH g f U = U • (∑ i, repulsion (allProbes X Y i)) -
      (liftField (linksOf g ⊗ₖ (1:Mat (Finset Y))) + liftField ((1:Mat (Finset X)) ⊗ₖ linksOf f)) -
      (chargeBase g U + chargeBase f U) • (1+1) := by
  change liftField (combined g f U) - U • _ = _
  rw [combined_eq,lift_sub,lift_sub,lift_real,lift_real,lift_add,lift_sum,
    show liftField (1:Mat (Finset X × Finset Y)) = 1+1 by rw [liftField,channel_one]]
  simp only [repulsion,sum_sub_distrib,← Finset.smul_sum,smul_sub,smul_smul]
  module


end Virtual

end Exciton
