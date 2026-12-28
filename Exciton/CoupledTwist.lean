module

public import Exciton.CoupledEntries

/-! The exchange across a face has twice the microscopic Peierls phase. The two components can have different orientations. -/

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

variable {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [Fintype R] {U : ℝ}
    {g : Net X E} {f : Net X R} {L : Finset X} {C : Mat X}

def curved (n : ℕ) (z : ℂ) :=
  diagonalPart n - z^2 • hoppingPart n - (z⁻¹)^2 • (hoppingPart n)ᴴ

theorem curved_one (n : ℕ) : curved n 1 = exchange n := by simp [curved,exchange]

theorem edge_law (h : Connected g U) (k : Connected f U) (hl : Lᶜ.card < L.card)
    (hn : n + Lᶜ.card = L.card) (hc : C ≠ 0) (z : ℂ) :
    (phasedLaw h k L L C 1 z).submatrix (labels hn) (labels hn) =
      Virtual.offset h k hl hl C 1 • (1:Mat (Pair n)) +
      Virtual.bond h k hl hl C • curved n z := by
  have hw := Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (bond_pos h k hl hl hc)).2.symm
  ext i j
  rw [submatrix_apply,phasedLaw,law,forwardLaw,dite_eq_left ⟨hl,hl⟩,dite_eq_left ⟨hl,hl⟩]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,conjTranspose_apply,
    of_apply,Complex.star_def,labels,Equiv.prodCongr_apply,Prod.map]
  rw [operator_eq hn _ _ hw i j,forward hn _ i j,forward hn _ j i,map_mul,map_neg,hw]
  simp only [curved,exchange,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,
    conjTranspose_apply,Complex.star_def]
  ring

end Coupled

end Exciton
