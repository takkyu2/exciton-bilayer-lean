module

public import Exciton.Alignment

/-! The relation between the commutators of a return hop and a directed pair hop. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}


variable {δ : ℝ} {F G H : Mat I}

def stays (G V : Mat I) := -(V*G*Vᴴ + Vᴴ*G*V)

theorem opposite (A B : Mat I) : bracket A B = -bracket B A := (neg_sub ..).symm

theorem bracket_adjoint (A B : Mat I) : (bracket A B)ᴴ = bracket Bᴴ Aᴴ := by
  change (A*B-B*A)ᴴ = Bᴴ*Aᴴ-Aᴴ*Bᴴ
  rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul]

theorem differentiate (ha : Commute A R) (hg : Commute G R) (hf : Commute G F)
    (h : bracket Aᴴ R = δ • bracket A F) :
    bracket (stays G A) R = δ • bracket (-(A*G*A)) F := by
  have hr : bracket R Aᴴ = δ • bracket F A := by
    rw [opposite,h,opposite A F,smul_neg,neg_neg]
  have hh : bracket R A = 0 := sub_eq_zero.mpr ha.symm.eq
  have hk : bracket R G = 0 := sub_eq_zero.mpr hg.symm.eq
  have hl : bracket F G = 0 := sub_eq_zero.mpr hf.symm.eq
  rw [opposite,opposite _ F]
  simp only [stays,map_neg,map_add,bracket_mul,hr,hh,hk,hl,Matrix.mul_zero,
    Matrix.zero_mul,zero_add,add_zero,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_neg]
  abel

theorem back_swap (h : bracket Aᴴ R = δ • bracket A F) (he : δ*δ = 1) :
    bracket Aᴴ Fᴴ = δ • bracket A Rᴴ := by
  have hb := congrArg Matrix.conjTranspose h
  rw [bracket_adjoint,conjTranspose_conjTranspose,conjTranspose_smul,star_trivial,
    bracket_adjoint,opposite Rᴴ,opposite Fᴴ,smul_neg,neg_inj] at hb
  rw [hb,smul_smul,he,one_smul]


end Virtual

end Exciton
