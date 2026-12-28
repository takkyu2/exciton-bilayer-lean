module

public import Exciton.CellEnergy

/-! A many-body bound in terms of the energy on the cell lattice. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

namespace Tiling
variable {D} (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)


open Layout

include A hN in
theorem cell_dirichlet {K d : ℕ} {γ b β : ℝ}
    (q : Admissible D N m p K d γ b β h) (x y : Box P N)
    (v : Point N → ℝ) (hv : ∀ e, |grad (grid (0 : Edge N → ℝ)) v e| ≤ 1) :
    let C := ceiling p K d γ b * Fintype.card (Point P)
    ‖G (grid (repeatCell P N (weights D t h))) m U β 0 x y‖ ≤
      Real.exp (C * (1 + β*h^2) * (∑ i, grad (grid (0 : Edge N → ℝ)) v i ^ 2) -
        2 * (v (cell P N y) - v (cell P N x))) := by
  intro C
  have : Nonempty T := ⟨D.label 0⟩
  have he : full ((stack D N).assemble (loose D N) h) U 0 0 =
      full (grid (repeatCell P N (weights D t h))) U 0 0 := A.as_full hN h 0 0
  have hG := q.dirichlet (dense_grad D v) (fun e => (lower_grad D v e).trans (hv _)) x y
  simp only [G,Z,heat,H,he] at hG
  refine hG.trans (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
  have hb := q.temp
  have hc := ceiling_pos p K d γ b
  refine (mul_le_mul_of_nonneg_left (lower_price D v) (by positivity :
    0 ≤ ceiling p K d γ b * (1 + β*h^2))).trans ?_
  unfold C
  exact le_of_eq (by ring)

end Tiling

end Tile

end Exciton
