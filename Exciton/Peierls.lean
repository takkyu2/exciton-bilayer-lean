module

public import Exciton.Twin

/-! Projected Peierls inequality for an arbitrary Hermitian trial Hamiltonian. -/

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

def arm (I : Type) [DecidableEq I] (b : Bool) : Matrix (Bool × I) I ℂ :=
  Matrix.of fun i j => if i = (b,j) then 1 else 0

theorem mass_mono (ha : A.IsHermitian) (hp : P ≤ Q) : massOf P A ≤ massOf Q A := by
  have he := (Magnet.positive_trace (exp_positive ha).posSemidef (Matrix.le_iff.mp hp)).1
  rw [Matrix.mul_sub,trace_sub,Complex.sub_re] at he
  exact sub_nonneg.mp he

theorem arm_unit (p : Bool) : (arm I p)ᴴ * arm I p = 1 := by
  ext i j
  simp [arm,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem arm_sep (I : Type) [DecidableEq I] [Fintype I] :
    (arm I false)ᴴ * arm I true = 0 := by
  ext i j
  simp [arm,Matrix.mul_apply]

theorem peierls (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : Cut P) (hc : Commute A P) (x : ℝ) :
    (1+x) * massOf P A + mean A P (B-A) ≤ Real.exp x * massOf P B :=
  twin_shift ha hb (arm_unit false) (arm_unit true) (arm_sep I) hp hc x

theorem peierls_zero (ha : A.IsHermitian) (hp : Cut P) (hs : P*A*P = 0) :
    P.trace.re ≤ massOf P A := by
  have ht := peierls (by simp [IsHermitian] : (0:Mat I).IsHermitian) ha hp
    (Commute.zero_left P) 0
  simpa only [mean,LinearMap.coe_mk,AddHom.coe_mk,massOf,hs,exp_zero,Matrix.one_mul,
    sub_zero,trace_zero,Complex.zero_re,add_zero,one_mul,Real.exp_zero] using ht


end Thermal

end Exciton
