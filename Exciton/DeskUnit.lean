module

public import Exciton.DeskCut

/-! Real Fourier angles preserve the Hilbert operator norm at the cut. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (f : (i : I) → X i → ℝ) (t : ℝ) (i : I)

omit [Fintype I] [DecidableEq I] in
theorem tag_unit : (numberTag f t i)ᴴ * numberTag f t i = 1 := by
  ext x y
  rw [numberTag,mul_diagonal,conjTranspose_apply,diagonal_apply,Matrix.one_apply]
  by_cases he : y=x
  · subst y
    rw [ite_eq_left rfl,ite_eq_left rfl]
    simp only [Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I,mul_neg,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]
  simp [he,Ne.symm he]

omit [Fintype I] [DecidableEq I] in
theorem tag_size [∀ j, Nonempty (X j)] : ‖numberTag f t i‖ = 1 := by
  have h := congrArg norm (tag_unit f t i)
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at h
  nlinarith [norm_nonneg (numberTag f t i)]

end Desk

end Exciton
