module

public import Exciton.CellPerimeter

/-! Identify every strong microscopic bond once, including on anisotropic tori. -/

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

/-- A finite certificate: the oriented strong bonds are precisely the internal edges. -/
structure Tiling (D : Layout T (Point P) U) (t : ℝ) where
  edge : D.Strong → Edge P
  src : ∀ i, (edge i).1 = D.dense.src i
  dst : ∀ i, tip (edge i) = D.dense.dst i
  amp : ∀ i, D.dense.amp i = t
  inj : Function.Injective edge
  covers : ∀ e, inside D e ↔ e ∈ Set.range edge

namespace Tiling
omit [DecidableEq T] [Fintype T]
variable {D} (A : Tiling D t) (N : ι → ℕ) [∀ i, NeZero (N i)]

def origin (j : (stack D N).Strong) : D.Strong := ⟨j.1.1,j.2⟩

def liftEdge (j : (stack D N).Strong) : Bond P N :=
  ((stack D N).dense.src j, (A.edge (origin N j)).2)

def foot (e : Bond P N) : Edge P := (within P N e.1,e.2)

theorem capture (j : (stack D N).Strong) :
    foot N (A.liftEdge N j) = A.edge (origin N j) ∧
    cell P N (A.liftEdge N j).1 = j.1.2 := by
  have hj := address D N j.1.1 j.1.2 ((D.piece j.1.1).f.src j.2)
  exact ⟨Prod.ext (hj.1.trans (A.src (origin N j)).symm) rfl,hj.2⟩

theorem resident (j : (stack D N).Strong) : inside D (foot N (A.liftEdge N j)) := by
  rw [A.covers,(A.capture N j).1]
  exact ⟨_,rfl⟩

theorem destination (hN : ∀ i, 3 ≤ N i) (j : (stack D N).Strong) :
    tip (A.liftEdge N j) = (stack D N).dense.dst j := by
  have hd := address D N j.1.1 j.1.2 ((D.piece j.1.1).f.dst j.2)
  have hs := (same D hN (A.liftEdge N j).1 (A.liftEdge N j).2).2 (A.resident N j)
  rw [label,label] at hs
  apply cell_ext (P := P) (N := N)
  · exact ((Prod.mk.inj hs).2.trans (A.capture N j).2).trans hd.2.symm
  · rw [show A.liftEdge N j = ((A.liftEdge N j).1,(A.liftEdge N j).2) from rfl,internal_value]
    change tip (foot N (A.liftEdge N j)) = _
    rw [(A.capture N j).1,A.dst]
    exact hd.1.symm

theorem unique : Function.Injective (A.liftEdge N) := by
  rintro ⟨⟨a,s⟩,x⟩ ⟨⟨b,r⟩,y⟩ he
  have h₁ := congrArg (foot N) he
  rw [(A.capture N _).1,(A.capture N _).1] at h₁
  have h₂ := congrArg (fun e => cell P N e.1) he
  change cell P N (A.liftEdge N _).1 = cell P N (A.liftEdge N _).1 at h₂
  rw [(A.capture N _).2,(A.capture N _).2] at h₂
  change s = r at h₂
  subst r
  have hv := congrArg (fun z : D.Strong => (⟨(z.1,s),z.2⟩ : (stack D N).Strong)) (A.inj h₁)
  exact hv

theorem image (e : Bond P N) (hi : inside D (foot N e)) :
    ∃ j, A.liftEdge N j = e := by
  obtain ⟨⟨a,k⟩,hk⟩ := (A.covers _).1 hi
  let j : (stack D N).Strong := ⟨(a,cell P N e.1),k⟩
  have hu := (A.capture N j).1.trans hk
  exact ⟨j,Prod.ext (cell_ext (A.capture N j).2 (congrArg Prod.fst hu)) (Prod.mk.inj hu).2⟩

end Tiling


end Tile

end Exciton
