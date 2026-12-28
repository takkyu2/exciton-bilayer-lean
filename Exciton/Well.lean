module

public import Exciton.BlockFirst

/-! Local gap estimates without selecting a basis of the low subspace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
open scoped MatrixOrder

variable {γ : ℝ}

/-- A local gapped Hamiltonian, allowed to act on a larger space or on a number sector. -/
structure Well (A P : Mat I) (γ : ℝ) : Prop where
  adj : A.IsHermitian
  cut : Cut P
  low : A*P = 0
  pos : 0 < γ
  gap : γ • (1-P) ≤ A

theorem well_of_gapped (h : Gapped A W γ) : Well A (W*Wᴴ) γ :=
  ⟨h.adj,⟨by simp [IsHermitian],h.proj⟩,by rw [← Matrix.mul_assoc,h.low,Matrix.zero_mul],
   h.pos,Matrix.le_iff.mpr h.gap⟩

namespace Well

theorem start (h : Well A P γ) : P*A = 0 := by
  simpa only [conjTranspose_mul,h.adj.eq,h.cut.adj.eq,conjTranspose_zero] using
    congrArg Matrix.conjTranspose h.low

theorem ge (h : Well A P γ) : 0 ≤ A := (smul_nonneg h.pos.le h.cut.flip.ge).trans h.gap

theorem kernel (h : Well A P γ) (hu : A*B = 0) : P*B = B := by
  have ht := (Matrix.le_iff.mp h.gap).conjTranspose_mul_mul_same B
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc Bᴴ A,hu,Matrix.mul_zero,zero_sub,
    Matrix.mul_smul,Matrix.smul_mul] at ht
  have hq : 0 ≤ Bᴴ * (1-P) * B :=
    ((Matrix.nonneg_iff_posSemidef.mp h.cut.flip.ge).conjTranspose_mul_mul_same B).nonneg
  have hz := le_antisymm (neg_nonneg.mp ht.nonneg) (smul_nonneg h.pos.le hq)
  have hl := (smul_eq_zero.mp hz).resolve_left h.pos.ne'
  have he : ((1-P)*B)ᴴ * ((1-P)*B) = 0 := by
    rw [conjTranspose_mul,h.cut.flip.adj.eq,Matrix.mul_assoc,← Matrix.mul_assoc (1-P),
      h.cut.flip.square,← Matrix.mul_assoc,hl]
  have hx : (1-P)*B = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp he
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hx
  exact hx.symm

end Well


end Circuit

end Exciton
