module

public import Exciton.LocalCore

/-! Combine two commuting local gaps and keep both parities on the resulting common kernel. -/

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

open scoped MatrixOrder
variable {γ δ : ℝ}

theorem decrease (h : Well A P γ) (hp : 0 < δ) (he : δ ≤ γ) :
    Well A P δ :=
  ⟨h.adj,h.cut,h.low,hp,(smul_le_smul_of_nonneg_right he h.cut.flip.ge).trans h.gap⟩

theorem joined_well (h : Well A P γ) (k : Well B Q γ) (hc : Commute A B) :
    Well (A+B) (P*Q) γ := by
  have hp := h.projection_commutes hc
  have hs := (k.projection_commutes hp.symm).symm
  refine ⟨h.adj.add k.adj,h.cut.joint k.cut hs,?_,h.pos,?_⟩
  · rw [Matrix.add_mul,← Matrix.mul_assoc,h.low,Matrix.zero_mul,zero_add,
      ← Matrix.mul_assoc,hp.symm.eq,Matrix.mul_assoc,k.low,Matrix.mul_zero]
  exact (smul_le_smul_of_nonneg_left (h.cut.union_le k.cut hs) h.pos.le).trans
    (by rw [smul_add]; exact add_le_add h.gap k.gap)


end Embed

end Exciton
