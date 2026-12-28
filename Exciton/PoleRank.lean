module

public import Exciton.PoleCheck

/-! Read the return in a single normalized product multiplet column. -/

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

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


open Embed
variable {M' : Matrix I J ℂ} {i : J}

omit [DecidableEq I] in
theorem rank_cut (h : M'ᴴ*M' = 1) (i : J) : Cut (unitAt M' i i) :=
  ⟨unit_adj ..,by rw [unit_mul h,ite_eq_left rfl]⟩

theorem rank_norm (h : M'ᴴ*M' = 1) (i : J) : ‖unitAt M' i i‖ = 1 := by
  have hn : unitAt M' i i ≠ 0 := by
    intro he
    have ht := congrArg (fun D => M'ᴴ * D * M') he
    simp only [unitAt,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul] at ht
    rw [Matrix.mul_assoc,h,Matrix.mul_one] at ht
    simpa using congrArg (fun D => D i i) ht
  have hp := rank_cut h i
  have he := l2_opNorm_conjTranspose_mul_self (unitAt M' i i)
  rw [hp.adj.eq,hp.square] at he
  nlinarith [norm_pos_iff.mpr hn]

omit [DecidableEq I] in
theorem rank_fix (h : A *ᵥ M'.col i = M'.col i) :
    A * unitAt M' i i = unitAt M' i i := by
  ext x y
  have ht := congrFun h x
  simp only [mulVec,dotProduct,col,transpose_apply] at ht
  simp only [Matrix.mul_apply,unit_entry,← mul_assoc,← Finset.sum_mul,ht]

omit [DecidableEq I] in
theorem rank_value (A : Mat I) (M : Matrix I J ℂ) (i : J) :
    unitAt M i i * A * unitAt M i i = (Mᴴ*A*M) i i • unitAt M i i := by
  ext x y
  simp only [Matrix.mul_apply,unit_entry,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [Complex.star_def]; ring

theorem rank_eval (h : M'ᴴ*M' = 1) (i : J) (A : Mat I) (U a : ℝ) :
    ‖U • (unitAt M' i i * A * unitAt M' i i) - a • unitAt M' i i‖ =
    ‖(U:ℂ)*(M'ᴴ*A*M') i i - a‖ := by
  rw [rank_value,← Complex.coe_smul,← Complex.coe_smul a,smul_smul,← sub_smul,
    norm_smul,rank_norm h,mul_one]

end Fermi

end Exciton
