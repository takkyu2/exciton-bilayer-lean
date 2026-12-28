module

public import Exciton.ThermalContact

/-! The counterflow kinetic energy is a sum of lifts with a common directed phase for both species. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def motion (g : Net X E) (A : E → ℝ) :=
  ∑ i, weight (g.amp i) (A i) • liftField (singleHop (g.dst i) (g.src i))

theorem lift_hop (x y : X) :
    liftField (singleHop x y) = singleHop x y ⊗ₖ 1 + 1 ⊗ₖ singleHop x y := by
  change singleHop x y ⊗ₖ bar 1 + 1 ⊗ₖ bar (singleHop x y) = _
  rw [bar_one,bar_hop]

theorem motion_eq (hg : Proper g) (A : E → ℝ) :
    motion g A = forward g A false - (forward g (-A) true)ᴴ := by
  rw [motion,forward,forward,conjTranspose_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [lift_hop,hop_false,hop_true,ite_eq_right (hg i),zero_sub,conjTranspose_smul,
    conjTranspose_kronecker,conjTranspose_one,conjTranspose_neg,singleHop_adj,Complex.star_def,
    weight_conj,Pi.neg_apply,neg_neg,kronecker_neg,smul_neg,sub_neg_eq_add,smul_add]

theorem onsite_eq (X : Type) [Fintype X] [DecidableEq X] (U : ℝ) :
    U • (∑ x : X, hop x x false * hop x x true) - (U / 2) • bias X =
      U • ∑ x : X, repulsion (singleHop x x) := by
  have ht (x : X) : channel (singleHop x x) (singleHop x x) =
      singleHop x x ⊗ₖ singleHop x x := by
    change singleHop x x ⊗ₖ bar (singleHop x x) = _
    rw [bar_hop]
  simp only [bias,Magnet.mass,kron_sum_left,kron_sum_right,hop_false,hop_diag_true,
    ← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,repulsion,lift_hop,ht]
  simp only [kron_sub_right,
    sum_sub_distrib,sum_add_distrib,← Finset.smul_sum]
  module

def centeredFlow (g : Net X E) (U : ℝ) (A : E → ℝ) :=
  full g U A (-A) - (U / 2) • bias X

theorem centeredFlow_eq (hg : Proper g) (U : ℝ) (A : E → ℝ) :
    centeredFlow g U A =
    U • (∑ x : X, repulsion (singleHop x x)) - (motion g A + (motion g A)ᴴ) := by
  rw [centeredFlow,full,motion_eq hg,conjTranspose_sub,conjTranspose_conjTranspose,
    ← onsite_eq]
  abel


end Virtual

end Exciton
