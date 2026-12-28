module

public import Exciton.Longitudinal

/-! A charge grading with an independent real counting field per species site. -/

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


variable {S : Type} [Fintype S] [DecidableEq S] {c : S → Mat I}

def countField (c : S → Mat I) (d : S → ℝ) :=
  ∑ i, d i • (c i * (c i)ᴴ)

omit [DecidableEq S] [DecidableEq I] in
theorem count_hermitian (c : S → Mat I) (d : S → ℝ) :
    (countField c d).IsHermitian := by
  simp [countField,IsHermitian,conjTranspose_sum]

theorem Creators.grade (h : Creators c) (d : S → ℝ) (x : S) :
    bracket (countField c d) (c x) = d x • c x := by
  rw [opposite,countField,map_sum]
  have he (i : S) : bracket (c x) (c i * (c i)ᴴ) = -(if i = x then c i else 0) := by
    rw [opposite]
    exact congrArg Neg.neg (h.move i i x)
  simp [he,smul_ite]

theorem Creators.grade_adj (h : Creators c) (d : S → ℝ) (x : S) :
    bracket (countField c d) (c x)ᴴ = -(d x • (c x)ᴴ) := by
  have he := congrArg Matrix.conjTranspose (h.grade d x)
  rw [bracket_adjoint,(count_hermitian c d).eq,conjTranspose_smul,star_trivial] at he
  rw [opposite,he]

theorem Creators.charge (h : Creators c) (d : S → ℝ) (x y : S) :
    bracket (countField c d) (c x * (c y)ᴴ) =
    (d x - d y) • (c x * (c y)ᴴ) := by
  rw [bracket_mul,h.grade,h.grade_adj,sub_smul,Matrix.smul_mul,Matrix.mul_neg,
    Matrix.mul_smul,sub_eq_add_neg]

theorem lift_bracket (A B : Mat I) :
    bracket (liftField A) (liftField B) = liftField (bracket A B) := by
  change liftField A * liftField B - liftField B * liftField A = liftField (A*B-B*A)
  rw [lift_sub]
  simp only [liftField,Matrix.add_mul,Matrix.mul_add,channel_mul,one_mul,mul_one]
  abel


end Virtual

end Exciton
