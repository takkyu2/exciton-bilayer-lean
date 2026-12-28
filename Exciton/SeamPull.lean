module

public import Exciton.CellSeam

/-! Pull the seam back exactly to the weak bonds and compare the two curvatures. -/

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


include A hN in
omit [Fintype T] [DecidableEq T] in
theorem pull_seam (r : ι → ℝ) :
    seam (fun i => P i*N i) r ∘ A.bonds hN =
      (stack D N).twist (shortSeam D N r) := by
  funext e
  cases e with
  | inr i => rfl
  | inl i =>
    let j := A.liftEdge N i
    change seam (fun i => P i*N i) r j = 0
    exact ite_eq_right (fun hw => boundary_weak D (mem_face.mpr (wrap j.1 j.2 hw).1)
      (A.resident N i))

include A hN in
theorem pull_curve (h β : ℝ) (m : ℕ) (r : ι → ℝ) :
    let φ := seam (fun i => P i*N i) r
    let ψ := (stack D N).twist (shortSeam D N r)
    curvature (grid (repeatCell P N (weights D t h))) m U β φ φ =
      curvature ((stack D N).assemble (loose D N) h) m U β ψ ψ := by
  intro φ ψ
  have he (s : ℝ) :
      full ((stack D N).assemble (loose D N) h) U (s • ψ) (s • ψ) =
        full (grid (repeatCell P N (weights D t h))) U (s • φ) (s • φ) := by
    have ht : s • ψ = (s • φ) ∘ A.bonds hN := by
      rw [show ψ = _ from (A.pull_seam hN r).symm]
      rfl
    rw [ht,A.as_full hN]
  simp only [curvature,free,Exciton.Z,heat,H,he]

end Tiling

omit [Fintype T] in
theorem pairs_bound :
    Fintype.card (Pairs (stack D N).label (loose D N)) ≤ Fintype.card (Box P N) * Fintype.card ι := by
  rw [← Fintype.card_prod]
  have hh : Fintype.card (Light D N) ≤ Fintype.card (Bond P N) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  unfold Pairs
  rw [Fintype.card_coe]
  exact card_image_le.trans ((card_univ).le.trans hh)


end Tile

end Exciton
