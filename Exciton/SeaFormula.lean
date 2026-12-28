module

public import Exciton.SeaCompress
public import Exciton.SeaDifference
public import Exciton.CounterFlow

/-! Exact free compression of the on-site term as a scalar and a positive square. -/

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


def both (g : Net X E) := channel (occupied g) (occupied g)
def costAt (g : Net X E) (x : X) := (1 - weightAt g x ^ 2)/4
def price (g : Net X E) := ∑ x, costAt g x
def deviation (g : Net X E) (x : X) := diff (localOcc g x)
def form (g : Net X E) := ∑ x, deviation g x * deviation g x

theorem both_cut (g : Net X E) : Cut (both g) := by
  constructor
  · rw [IsHermitian,both,channel_adjoint,(occupied_cut g).adj.eq]
  rw [both,channel_mul,(occupied_cut g).square]

theorem profile_square (g : Net X E) (x : X) :
    profile g x * profile g x = profile g x - costAt g x • 1 := by
  rw [profile,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one,
    localOcc_square,pedestal,costAt]
  module

theorem profile_price (g : Net X E) (x : X) :
    repulsion (profile g x) =
    costAt g x • (1:Mat (Fock X)) + (1/2 : ℝ) • (deviation g x * deviation g x) := by
  have he : deviation g x = diff (profile g x) := (diff_shift _ _).symm
  rw [he,diff_square,profile_square,lift_sub,lift_real,repulsion]
  have hs (I : Type) [DecidableEq I] : liftField (1:Mat I) = (2:ℝ) • (1:Mat (I × I)) := by
    rw [liftField,channel_one,two_smul]
  rw [hs]
  module

theorem compressed_repulsion (hs : Alternating g L) (x : X) :
    both g * repulsion (singleHop x x) * both g = repulsion (profile g x) * both g := by
  simp only [repulsion,liftField,both,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,channel_mul,Matrix.mul_one,Matrix.one_mul,
    (occupied_cut g).square,compressed_site hs]

def onsite (X : Type) [Fintype X] [DecidableEq X] :=
  ∑ x : X, repulsion (singleHop x x)

theorem compressed_onsite (hs : Alternating g L) :
    both g * onsite X * both g =
    (price g • (1 : Mat (Fock X)) + (1/2:ℝ) • form g) * both g := by
  simp only [onsite,Finset.mul_sum,Finset.sum_mul,compressed_repulsion hs,profile_price,
    Matrix.add_mul,Matrix.smul_mul,sum_add_distrib,price,form,Finset.sum_smul,Finset.smul_sum]

end Fermi

end Exciton
