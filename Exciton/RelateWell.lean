module

public import Exciton.PhysicalPressure

/-! Intertwiners of two gapped Hamiltonians also intertwine their projections and reduced inverses. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}

theorem projection_through (h : Well A P γ) (k : Well B' P' δ) (ha : Through W A B') :
    Through W P P' := by
  have hl : P * W * (1 - P') = 0 := by
    rw [← k.inverse_right,Matrix.mul_assoc,← Matrix.mul_assoc W,← ha,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,h.start,Matrix.zero_mul,Matrix.zero_mul]
  have hr : (1 - P) * W * P' = 0 := by
    rw [← h.inverse_left,Matrix.mul_assoc (green h.adj) A W,ha,Matrix.mul_assoc,
      Matrix.mul_assoc W,k.low,Matrix.mul_zero,Matrix.mul_zero]
  rw [Matrix.mul_sub,Matrix.mul_one,sub_eq_zero] at hl
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,sub_eq_zero] at hr
  exact hl.trans hr.symm

theorem inverse_through (h : Well A P γ) (k : Well B' P' δ) (ha : Through W A B') :
    Through W (green h.adj) (green k.adj) := by
  have hp := projection_through h k ha
  have ht : P' * green k.adj = 0 := by
    simpa only [conjTranspose_mul,(green_hermitian _).eq,k.cut.adj.eq,
      conjTranspose_zero] using congrArg Matrix.conjTranspose k.annihilates
  calc
    green h.adj * W = green h.adj * W * (1 - P') := by
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc,← hp,← Matrix.mul_assoc,
        h.annihilates,Matrix.zero_mul,sub_zero]
    _ = (1 - P) * W * green k.adj := by
      rw [← k.inverse_right,← h.inverse_left,Matrix.mul_assoc,← Matrix.mul_assoc W,
        ← ha,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,hp,Matrix.mul_assoc W,ht,
        Matrix.mul_zero,sub_zero]

omit [DecidableEq I] [DecidableEq J] in
theorem in_order {K : Type} [Fintype K] {V : Matrix J K ℂ} {F : Mat K}
    (ha : Through W A B') (hb : Through V B' F) : Through (W*V) A F := by
  rw [Through,← Matrix.mul_assoc,ha,Matrix.mul_assoc,hb,Matrix.mul_assoc]


end Embed

end Exciton
