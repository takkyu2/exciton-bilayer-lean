module

public import Exciton.CellGap
public import Exciton.FlexibleDecay
public import Exciton.FlexibleResponse

/-! Reweighted cell interfaces in the actual two-valued torus, keeping all interior bonds fixed. -/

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

open Weak Expansion
variable {β b x ω : ℝ} {f f' : Bond P N → ℝ}

def alter (D : Layout T (Point P) U) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (f : Bond P N → ℝ) : Net (Box P N) (Light D N) where
  dst := (loose D N).dst
  src := (loose D N).src
  amp e := if e.val ∈ face P N then f e.val else 1

omit [Fintype T] [DecidableEq T] in
theorem boundary_weak (D : Layout T (Point P) U) {e : Bond P N} (he : e ∈ face P N) :
    ¬ inside D (foot N e) :=
  fun hi => hi.1 ((boundary_iff _ _).mp (mem_face.mp he))

omit [Fintype T] [DecidableEq T] in
theorem boundary_amp (D : Layout T (Point P) U) (t h : ℝ) {e : Bond P N} (he : e ∈ face P N) :
    (grid (repeatCell P N (weights D t h))).amp e = h :=
  ite_eq_right (boundary_weak D he)

include A hN

omit [DecidableEq T] [Fintype T] in
theorem alter_amp (h : ℝ) (j : (stack D N).Edges (Light D N)) :
    ((stack D N).assemble (alter D N f) h).amp j =
      (reweight (grid (repeatCell P N (weights D t h))) (face P N) f).amp (A.bonds hN j) := by
  have he := (A.agree hN h j).2.2
  simp only [Weak.reweight,grid,← he]
  cases j with
  | inl i =>
    rw [ite_eq_right (show A.bonds hN (Sum.inl i) ∉ face P N from
      fun hf => boundary_weak D (e := A.liftEdge N i) hf (A.resident N i))]
    rfl
  | inr e =>
    change h * (if e.val ∈ face P N then f e.val else 1) =
      if e.val ∈ face P N then f e.val * (h*1) else h*1
    split <;> ring

theorem alter_forward (h : ℝ) (b : Bool) :
    forward ((stack D N).assemble (alter D N f) h) 0 b =
      forward (reweight (grid (repeatCell P N (weights D t h))) (face P N) f) 0 b := by
  let w := reweight (grid (repeatCell P N (weights D t h))) (face P N) f
  simp only [forward,Pi.zero_apply]
  refine Eq.trans ?_ ((A.bonds hN).sum_comp (fun e => weight (w.amp e) 0 • hop (w.dst e) (w.src e) b))
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨hs,hd,_⟩ := A.agree hN h i
  rw [A.alter_amp hN h]
  exact congrArg (fun H => weight (w.amp (A.bonds hN i)) 0 • H)
    (congrArg₂ (fun x y => hop x y b) hd hs)

theorem alter_mass (h β : ℝ) (m : ℕ) :
    Z ((stack D N).assemble (alter D N f) h) m U β 0 0 =
      Z (reweight (grid (repeatCell P N (weights D t h))) (face P N) f) m U β 0 0 := by
  simp only [Z,heat,H,full,A.alter_forward hN]

end Tiling

end Tile

end Exciton
