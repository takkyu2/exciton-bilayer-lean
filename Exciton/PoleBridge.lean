module

public import Exciton.PoleOcc

/-! The weak contact projected to the zero modes, with its original fermion parity string. -/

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


def pairBase (g : Net X E) (f : Net Y R) := occupied g ⊗ₖ occupied f

def narrowBit (g : Net X E) (f : Net Y R) (x : X) (y : Y) :=
  (lowMode g x * parity X) ⊗ₖ (lowMode f y)ᴴ

def narrow (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :=
  ∑ x, ∑ y, C x y • narrowBit g f x y

theorem pairBase_cut (g : Net X E) (f : Net Y R) : Cut (pairBase g f) := by
  constructor
  · simp only [IsHermitian,pairBase,conjTranspose_kronecker,(occupied_cut _).adj.eq]
  rw [pairBase,← mul_kronecker_mul,(occupied_cut _).square,(occupied_cut _).square]

theorem narrow_comm (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    Commute (pairBase g f) (narrow g f C) := by
  show _ * _ = _ * _
  have he (x : X) : Commute (occupied g) (lowMode g x * parity X) :=
    (lowMode_comm g x).mul_right (occupied_parity g)
  simp only [pairBase,narrow,narrowBit,Finset.mul_sum,Finset.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,← mul_kronecker_mul,(he _).eq,(low_adj_comm _ _).eq]

theorem narrow_project (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    pairBase g f * Virtual.bridge C * pairBase g f = narrow g f C * pairBase g f := by
  simp only [pairBase,Virtual.bridge,narrow,narrowBit,Finset.mul_sum,Finset.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul,← mul_kronecker_mul,Matrix.one_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [compress_hole,← Matrix.mul_assoc,Matrix.mul_assoc _ (parity X),← (occupied_parity g).eq,
    ← Matrix.mul_assoc,compress_bit,Matrix.mul_assoc,(occupied_parity g).eq,Matrix.mul_assoc]

end Fermi

end Exciton
