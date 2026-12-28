module

public import Exciton.ChargeCut

/-! Bound the thermal mass outside commuting local ground spaces by an energy and entropy estimate. -/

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

omit [DecidableEq I] in
theorem sub_cut (hp : Cut P) (hq : Cut Q) (hs : P*Q=Q) : Q ≤ P := by
  have ht : Q * P = Q := by
    simpa only [conjTranspose_mul,hp.adj.eq,hq.adj.eq] using congrArg Matrix.conjTranspose hs
  refine sub_nonneg.mp (Cut.ge ⟨by rw [IsHermitian,conjTranspose_sub,hp.adj.eq,hq.adj.eq],?_⟩)
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hp.square,ht,hs,hq.square,sub_self,
    sub_zero]

theorem energy_mean (ha : A.IsHermitian) (hp : Cut P) (hc : Commute A P)
    (hm : 1 ≤ massOf P A) (hd : Fintype.card I ≤ Real.exp x) (he : B ≤ -A + y • (1:Mat I)) :
    mean A P B ≤ (x+y) * massOf P A := by
  refine (mean_mono ha hp he).trans ?_
  rw [map_add,map_neg,map_smul,mean_one A hp,smul_eq_mul,add_mul]
  exact add_le_add (entropy ha hp hc hm hd) le_rfl

theorem trace_budget (ha : A.IsHermitian) (hp : Cut P)
    (hd : Fintype.card I ≤ Real.exp x) (he : A ≤ y • (1:Mat I)) :
    massOf P A ≤ Real.exp (x+y) := by
  have ht := trace_order ha he
  rw [exp_real_one,trace_smul,Complex.smul_re,trace_one,smul_eq_mul,Complex.natCast_re] at ht
  rw [Real.exp_add,mul_comm]
  refine (mass_mono ha hp.le).trans ?_
  rw [massOf,Matrix.mul_one]
  exact ht.trans (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le)

end Thermal

end Exciton
