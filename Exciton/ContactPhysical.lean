module

public import Exciton.PlaceFlow
public import Exciton.KeepFlow

/-! An exact isometric embedding of the microscopic canonical Hamiltonian at any counterflow phase. -/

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

variable {M : Major X Y} {δ : ℝ}

def reference (g : Net X E) (f : Net Y R) (U : ℝ) :=
  2 * (chargeBase g U + chargeBase f U)

theorem physical_eq (g : Net X E) (f : Net Y R) (U : ℝ) (hc : Aligned L O' C δ)
    (t θ : ℝ) :
    coupled g f U C (phase θ) t =
      placed (joinedNet g f C t) U (across θ) - reference g f U • 1 := by
  rw [coupled,placed,joint_motion g f hc,unionH_eq,← total_sym,threaded,
    conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_smul,Complex.star_def,
    phase_star,reference]
  module

def enter (M : Major X Y) (m : ℕ) : Matrix (Both X Y) (Sector (X ⊕ Y) m) ℂ := twoLayer M * slot m

theorem Reorder.enter_unit (h : Reorder M) (m : ℕ) :
    (enter M m)ᴴ * enter M m = 1 := by
  rw [enter,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (twoLayer M)ᴴ,
    h.double,Matrix.one_mul,slot_unit]

theorem Reorder.physical (h : Reorder M) (hg : Proper g) (hf : Proper f)
    (hc : Aligned L O' C δ) (m : ℕ) (U t θ : ℝ) :
    Through (enter M m) (coupled g f U C (phase θ) t)
      (H (joinedNet g f C t) m U (across θ) (-(across θ)) - reference g f U • 1) := by
  have hj := proper_join hg hf C t
  rw [physical_eq g f U hc]
  refine Through.sub ?_ (Through.one.real _)
  rw [enter,Through,← Matrix.mul_assoc,h.placed_flow hj U,Matrix.mul_assoc,
    through_flow hj,Matrix.mul_assoc]

theorem Reorder.thermal (h : Reorder M) (hg : Proper g) (hf : Proper f)
    (hc : Aligned L O' C δ) (m : ℕ) (U t θ β : ℝ) :
    (enter M m)ᴴ * exp ((-β) • coupled g f U C (phase θ) t) * enter M m =
      Real.exp (β * reference g f U) •
        heat (joinedNet g f C t) m U β (across θ) (-(across θ)) := by
  rw [Matrix.mul_assoc,((h.physical hg hf hc m U t θ).real (-β)).exp,
    ← Matrix.mul_assoc,h.enter_unit,Matrix.one_mul,smul_sub,smul_smul,neg_mul,neg_smul (β * reference g f U),
    sub_neg_eq_add,Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
    exp_real_one,Matrix.mul_smul,Matrix.mul_one]
  rfl


end Virtual

end Exciton
