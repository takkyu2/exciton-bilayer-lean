module

public import Exciton.SourceInsertion

/-! From an exponential trace comparison to a local Gibbs expectation, under the exact particle constraint. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}
open Magnet
variable {Z : Type} [Fintype Z] [DecidableEq Z] {m k n : ℕ}
variable {f : ℝ → ℝ → ℝ} {ν μ : ℝ}

variable {X Y : Mat (Fock Z)}

theorem field_tangent (hx : X.IsHermitian) (hc : Commute X (sectionAt Z m k))
    (hy : Y.IsHermitian) (hf : f m k = 0)
    (he : (exp (X + source Z f + Y)).trace.re ≤ Real.exp a * massOf (sectionAt Z m k) X) :
    mean X (sectionAt Z m k) Y ≤ a * massOf (sectionAt Z m k) X := by
  have hp := section_cut Z m k
  have hd := (hx.add (source_adj Z f)).add hy
  have hz := source_level (Z:=Z) m k f
  rw [Through,hf,zero_smul,Matrix.mul_zero] at hz
  have hn : mean X (sectionAt Z m k) (source Z f) = 0 := by
    change massOf _ X = _
    rw [Matrix.mul_assoc,hz,Matrix.mul_zero,massOf,Matrix.mul_zero,trace_zero,Complex.zero_re]
  have hu := peierls hx hd hp hc (-a)
  rw [add_assoc,add_sub_cancel_left,map_add,hn,zero_add,← add_assoc X] at hu
  have hl := mass_mono hd hp.le
  rw [show massOf 1 (X + source Z f + Y) = _ from
    (by simp [massOf] : massOf 1 _ = (exp (X + source Z f + Y)).trace.re)] at hl
  have hw := hu.trans (mul_le_mul_of_nonneg_left (hl.trans he) (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at hw
  linarith only [hw]

end Thermal

end Exciton
