module

public import Exciton.SoftUpper

/-! Resolve a thermal quadratic form in the common eigenbasis of the exponent. -/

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

theorem mass_cross (ha : A.IsHermitian) (B C : Mat I) :
    massOf (Bᴴ * C) A =
    ∑ i, ∑ j, Real.exp (ha.eigenvalues i) *
      (conj (rotate ha B j i) * rotate ha C j i).re := by
  have hs : rotate ha (Bᴴ * C) = (rotate ha B)ᴴ * rotate ha C := by
    have hr : ha.eigenvectorUnitary.val * ha.eigenvectorUnitary.valᴴ = 1 :=
      Unitary.coe_mul_star_self ha.eigenvectorUnitary
    simp only [rotate,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ha.eigenvectorUnitary.val _ _,hr,Matrix.one_mul]
  have he := spectral_sum ha (Bᴴ * C) (-1)
  rw [neg_neg,one_smul,hs] at he
  rw [massOf,he]
  simp only [one_mul,Matrix.mul_apply,conjTranspose_apply,starRingEnd_apply,Finset.mul_sum,
    Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem rotate_commutator (ha : A.IsHermitian) (B : Mat I) (i j : I) :
    rotate ha (A*B - B*A) j i =
      ((ha.eigenvalues j:ℂ) - ha.eigenvalues i) * rotate ha B j i := by
  let V := ha.eigenvectorUnitary.val
  let L := diagonal fun i => (ha.eigenvalues i:ℂ)
  have he : A = V * L * Vᴴ := ha.spectral_theorem
  have hu : Vᴴ * V = 1 := Unitary.coe_star_mul_self ha.eigenvectorUnitary
  have hl : Vᴴ * A = L * Vᴴ := by rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr : A * V = V * L := by rw [he,Matrix.mul_assoc,hu,Matrix.mul_one]
  change (Vᴴ * (A*B - B*A) * V) j i = _ * (Vᴴ * B * V) j i
  rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Vᴴ A,hl,
    ← Matrix.mul_assoc Vᴴ B A,Matrix.mul_assoc _ A V,hr,
    Matrix.mul_assoc L,Matrix.mul_assoc L,← Matrix.mul_assoc (Vᴴ * B)]
  rw [Matrix.sub_apply,show L = diagonal (fun i => (ha.eigenvalues i:ℂ)) from rfl,diagonal_mul,mul_diagonal,sub_mul]
  exact congrArg (_ - ·) (mul_comm _ _)

end Defect

end Exciton
