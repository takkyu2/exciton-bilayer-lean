module

public import Exciton.CellBonds

/-! A bijection of the assembled strong and weak edges with the full nearest-neighbour graph. -/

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

omit [DecidableEq T] [Fintype T]

variable (D) in
theorem outside (e : Light D N) (hN : ∀ i, 3 ≤ N i) :
    ¬inside D (foot N e.val) := fun hi => e.property ((same D hN _ _).2 hi)

def bonds (hN : ∀ i, 3 ≤ N i) : (stack D N).Edges (Light D N) ≃ Bond P N :=
  Equiv.ofBijective (Sum.elim (A.liftEdge N) Subtype.val) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (A.unique N h)
      · change A.liftEdge N i = j.val at h
        exact (outside D j hN (h ▸ A.resident N i)).elim
      · change i.val = A.liftEdge N j at h
        exact (outside D i hN (h.symm ▸ A.resident N j)).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro e
      by_cases hi : inside D (foot N e)
      · obtain ⟨i,hi⟩ := A.image N e hi
        exact ⟨Sum.inl i,hi⟩
      · exact ⟨Sum.inr ⟨e,fun he => hi ((same D hN _ _).1 he)⟩,rfl⟩)

include hN

theorem agree (h : ℝ) (j : (stack D N).Edges (Light D N)) :
    let B := (stack D N).assemble (loose D N) h
    B.src j = (A.bonds hN j).1 ∧ B.dst j = tip (A.bonds hN j) ∧
      B.amp j = repeatCell P N (weights D t h) (A.bonds hN j) := by
  intro B
  cases j with
  | inl i =>
    refine ⟨rfl,(A.destination N hN i).symm,?_⟩
    change D.dense.amp (origin N i) = weights D t h (foot N (A.liftEdge N i))
    rw [A.amp,weights,ite_eq_left (A.resident N i)]
  | inr e =>
    refine ⟨rfl,rfl,?_⟩
    change h * 1 = weights D t h (foot N e.val)
    rw [mul_one,weights,ite_eq_right (outside D e hN)]

end Tiling


end Tile

end Exciton
