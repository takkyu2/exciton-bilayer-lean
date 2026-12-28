module

public import Exciton.CoupledBasis

/-! The microscopic second-order pair operator is exactly the shifted spin square. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {U : ℝ}
    {g : Net X E} {L : Finset X} {C : Mat X}

theorem forward (hn : n + Lᶜ.card = L.card) (w : ℂ) (i j : Pair n) :
    outEntry L L w (numbers hn i.1).val (numbers hn i.2).val
      (numbers hn j.1).val (numbers hn j.2).val = -w * hoppingPart n i j := by
  simp only [outEntry,number_step,number_rung,hoppingPart,kroneckerMap_apply,rise,descend]
  split_ifs <;> first | ring1 | tauto

theorem diag_eq (hn : n + Lᶜ.card = L.card) (z w : ℂ) (i j : Pair n) :
    mainEntry X X z w 1 (numbers hn i.1).val (numbers hn i.2).val
      (numbers hn j.1).val (numbers hn j.2).val =
      (z • (1:Mat (Pair n)) + w • diagonalPart n) i j := by
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  simp only [mainEntry,number_same,Virtual.longitudinal,number_value,diagonalPart,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,kroneckerMap_apply,
    Matrix.one_apply,Prod.mk.injEq,zed,diagonal_apply,Complex.ofReal_one]
  split_ifs <;> subst_vars <;> first | ring1 | tauto

theorem operator_eq (hn : n + Lᶜ.card = L.card) (z w : ℂ) (hw : conj w = w) (i j : Pair n) :
    spinEntry L L z w 1 (numbers hn i.1).val (numbers hn i.2).val
      (numbers hn j.1).val (numbers hn j.2).val =
      (z • (1:Mat (Pair n)) + w • exchange n) i j := by
  rw [spinEntry,diag_eq,forward,forward,map_mul,map_neg,hw]
  simp only [exchange,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    conjTranspose_apply,Complex.star_def]
  ring

theorem local_law (h : Connected g U) (hl : Lᶜ.card < L.card)
    (hn : n + Lᶜ.card = L.card) (hc : C ≠ 0) :
    (law h h L L C 1).submatrix (labels hn) (labels hn) =
      Virtual.offset h h hl hl C 1 • (1:Mat (Pair n)) + Virtual.bond h h hl hl C • exchange n := by
  ext i j
  rw [law,dite_eq_left ⟨hl,hl⟩,submatrix_apply,of_apply]
  exact operator_eq hn _ _
    (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (bond_pos h h hl hl hc)).2.symm) i j

end Coupled

end Exciton
