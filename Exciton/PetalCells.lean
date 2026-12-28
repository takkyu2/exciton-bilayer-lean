module

public import Exciton.ShoreGeometry
public import Exciton.FragmentBound

/-! A single contact or high island has a connected enlarged support. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}

def occupied (P : Finset (BayPair h hu hw N ⊕ Place s r N)) :=
  touches h hu hw (markedCells h hu hw P.toLeft P.toRight)

theorem one_center (k : BayPair h hu hw N ⊕ Place s r N) :
    let Q := markedCells h hu hw ({k} : Finset _).toLeft ({k} : Finset _).toRight
    ∃ x ∈ Q, ∀ y ∈ Q, cellStep x y := by
  cases k with
  | inl i =>
    have hl : ({Sum.inl i} : Finset (BayPair h hu hw N ⊕ Place s r N)).toLeft = {i} := by
      ext; simp
    have hr : ({Sum.inl i} : Finset (BayPair h hu hw N ⊕ Place s r N)).toRight = ∅ := by
      ext; simp
    simp only [hl,hr,markedCells,footprint,singleton_biUnion,union_empty,cellsOf]
    have hm : (station h hu hw N).l i ∈ (station h hu hw N).ends i := by simp [Links.ends]
    refine ⟨_,mem_image_of_mem _ hm,fun y hy => ?_⟩
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact ends_step h hu hw hm ha
  | inr a =>
    have hl : ({Sum.inr a} : Finset (BayPair h hu hw N ⊕ Place s r N)).toLeft = ∅ := by
      ext; simp
    have hr : ({Sum.inr a} : Finset (BayPair h hu hw N ⊕ Place s r N)).toRight = {a} := by
      ext; simp
    simp [hl,hr,markedCells,footprint,cellsOf,cellStep]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem same_part (hs : Disjoint (nearby adjacent B) B')
    {x y : Point N} (hx : x ∈ B ∪ B') (hy : y ∈ B ∪ B') (he : cellStep x y) :
    x ∈ B ↔ y ∈ B := by
  rcases he with rfl|he
  · rfl
  constructor
  · exact fun ht => (mem_union.mp hy).resolve_right (disjoint_left.mp hs (covers ht he.1))
  exact fun ht => (mem_union.mp hx).resolve_right (disjoint_left.mp hs (covers ht he.2))

end Atlas

end Exciton
