module

public import Exciton.CrossMass

/-! A weighted tangent estimate for a local change of charge, valid for arbitrary matrices. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold

theorem scalar_tangent (a b x : ℝ) (z : ℂ) :
    (1+x) * (Real.exp a * (conj z * z).re) +
    Real.exp a * (conj z * (((b:ℂ) - a) * z)).re ≤
      Real.exp x * (Real.exp b * (conj (conj z) * conj z).re) := by
  have hs : (conj z * (((b:ℂ) - a) * z)).re =
      (b-a)*(conj z * z).re := by
    rw [mul_left_comm,← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have ht : 0 ≤ (conj z * z).re := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg z.re,sq_nonneg z.im]
  rw [hs,starRingEnd_self_apply,mul_comm z (conj z)]
  calc
    _ = (x+b-a+1) * Real.exp a * (conj z * z).re := by ring
    _ ≤ Real.exp (x+b-a) * Real.exp a * (conj z * z).re :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
        (Real.exp_pos _).le) ht
    _ = _ := by rw [← Real.exp_add,sub_add_cancel,Real.exp_add,mul_assoc]

theorem thermal_tangent (ha : A.IsHermitian) (B : Mat I) (x : ℝ) :
    (1+x) * massOf (Bᴴ * B) A + massOf (Bᴴ * (A*B-B*A)) A ≤
      Real.exp x * massOf (B * Bᴴ) A := by
  have he : rotate ha Bᴴ = (rotate ha B)ᴴ := by
    simp only [rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hr := mass_cross ha Bᴴ Bᴴ
  rw [conjTranspose_conjTranspose,he,sum_comm] at hr
  rw [hr,mass_cross ha B B,mass_cross ha B (A*B-B*A)]
  simp only [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [rotate_commutator,conjTranspose_apply]
  exact scalar_tangent _ _ _ _

end Defect

end Exciton
