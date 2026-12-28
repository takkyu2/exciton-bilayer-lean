module

public import Exciton.Layers
public import Exciton.Perimeter

/-! Application to the full periodic array. The metric counts cells, and all intra-cell weak bonds remain in the weight. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak Torus Torus.Plateau
variable {ι : Type} [DecidableEq ι] [Fintype ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ} {z : Source}

def links (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] :=
  weakSet (pairing a ha N) (axial a)

theorem cell_mate (a : ι) (ha : 2*p ≠ q) (x : Box (period a q) N) :
    cell (period a q) N ((pairing a ha N).pairs.mate x) = cell (period a q) N x := by
  let d := pairing a ha N
  let c := cell (period a q) N
  have hi (y) (hy : y ∈ d.start) : c (d.next y) = c y :=
    internal 0 (y,a) (start_inside a ha y hy)
  change c (d.opposite x) = c x
  rcases d.classify x with h|⟨y,hy,rfl⟩|h
  · rw [(Matching.first h).1]; exact hi x h
  · rw [(Matching.second hy).1]; exact (hi y hy).symm
  rw [h.1]

theorem levels (a : ι) (ha : 2*p ≠ q) (x : Point N) (h : ℝ) :
    Layers (pairing a ha N).pairs (array a p q N h) (links a ha N)
      (fun y => distance x (cell (period a q) N y)) := by
  constructor
  · intro u; rw [cell_mate]
  intro i _
  let w := repeatCell (period a q) N (pattern a p q 2 h)
  by_cases hi : i ∈ face (period a q) N
  · exact distance_lip w x i hi
  unfold array
  rw [internal w i hi]
  exact ⟨Nat.le_succ _,Nat.le_succ _⟩

theorem small_array (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)]
    (hi : Fintype.card ι ≤ 3) (hh : |h| ≤ scale) (hu : |U| ≤ scale) :
    Small (array a p q N h) (links a ha N) U := by
  refine ⟨fun x => (atEnds_grid _ _ x).trans (by omega),?_,hu⟩
  intro i h'
  rw [weak_value a ha h h']
  exact hh

theorem within_zero {E : Type} (Ω : Finset E) : Within Ω 0 0 0 1 := by
  simp [Within]

def bare (a : ι) (ha : 2*p ≠ q) (N : ι → ℕ) [∀ i, NeZero (N i)] (h U : ℝ) :=
  model (pairing a ha N).pairs (array a p q N h) (links a ha N) U 0 0 0 1

theorem array_decay (a : ι) (ha : 2*p ≠ q) (hi : Fintype.card ι ≤ 3)
    (hh : |h| ≤ scale) (hu : |U| ≤ scale) (hb : 2000 ≤ β) (hz : Strip β z)
    (x y : Box (period a q) N) :
    let d := (pairing a ha N).pairs
    let W := shifted d (bare a ha N h U) β z
    ‖(exp (β • W) * Orbital.insertion d x y).trace‖ ≤ ‖partition W β‖ *
      (256 / 4^(distance (cell (period a q) N x) (cell (period a q) N y))) :=
  (levels a ha (cell (period a q) N x) h).decay (x := x) (distance_same _) y
    (small_array a ha N hi hh hu) (within_zero _) hb hz

end Exciton.Cold
