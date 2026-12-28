module

public import Exciton.DockDrive

/-! Forward and backward selection of the exact charge slots, including the sign picked up by crossing. -/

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

theorem adj_up (x : X) (m : ℕ) :
    (dock (m+1))ᴴ * bit x true = inc m x * (dock m)ᴴ := by
  have hh := congrArg Matrix.conjTranspose (dock_down x m)
  rwa [conjTranspose_mul,conjTranspose_mul,bit_adj,Bool.not_false,conjTranspose_conjTranspose] at hh

theorem adj_down (x : X) (m : ℕ) :
    (dock m)ᴴ * bit x false = (inc m x)ᴴ * (dock (m+1))ᴴ := by
  have hh := congrArg Matrix.conjTranspose (dock_up x m)
  rwa [conjTranspose_mul,conjTranspose_mul,bit_adj,Bool.not_true] at hh

theorem cross_pass (C : Matrix X Y ℂ) (m n : ℕ) :
    Passage (bridge C) (dockPair (m+1) n) (dockPair m (n+1))
      (((-1:ℂ)^m) • transfer m n C) := by
  constructor
  · simp only [dockPair,conjTranspose_kronecker,← mul_kronecker_mul,dock_unit,one_kronecker_one]
  · simp only [dockPair,conjTranspose_kronecker,← mul_kronecker_mul,dock_unit,one_kronecker_one]
  · rw [dockPair,dockPair,conjTranspose_kronecker,← mul_kronecker_mul,dock_zero]
    ext; simp [kroneckerMap_apply]
  · simp only [bridge,dockPair,transfer,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
      Matrix.mul_smul,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_assoc,
      dock_sign,Matrix.mul_smul,smul_kronecker,Finset.smul_sum]
    apply sum_congr rfl
    intro x _
    refine sum_congr rfl fun y _ => ?_
    rw [dock_up,dock_down,smul_comm]
  simp only [bridge,dockPair,transfer,conjTranspose_kronecker,Matrix.sum_mul,Matrix.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,← mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_assoc,
    Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  refine sum_congr rfl fun y _ => ?_
  rw [adj_up,adj_down,Matrix.mul_assoc,sign_dock,Matrix.mul_smul,smul_kronecker,smul_comm]


end Virtual

end Exciton
