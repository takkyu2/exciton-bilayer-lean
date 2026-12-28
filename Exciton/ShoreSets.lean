module

public import Exciton.ShoreSource

/-! Union and disjointness identities for the actual enlarged sets of cells. -/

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
variable {I' : Finset (BayPair h hu hw N)} {R' : Finset (Place s r N)}

omit [∀ i, NeZero (N i)] in
theorem full_apart (hd : Disjoint Q Q') :
    Disjoint (fullCells s r Q) (fullCells s r Q') :=
  disjoint_left.mpr fun _ h k => disjoint_left.mp hd (on_board.mp h) (on_board.mp k)

omit [∀ i, NeZero (N i)] in
theorem full_union (Q Q' : Finset (Point N)) :
    fullCells s r (Q ∪ Q') = fullCells s r Q ∪ fullCells s r Q' := by ext; simp

theorem marks_union (I I' : Finset (BayPair h hu hw N)) (R R' : Finset (Place s r N)) :
    markedCells h hu hw (I ∪ I') (R ∪ R') =
      markedCells h hu hw I R ∪ markedCells h hu hw I' R' := by
  simp only [markedCells,footprint_union,cellsOf,image_union]
  exact union_union_union_comm ..

theorem touches_union (Q Q' : Finset (Point N)) :
    touches h hu hw (Q ∪ Q') = touches h hu hw Q ∪ touches h hu hw Q' := by
  simp only [touches,full_union,incident_union,footprint_union,cellsOf,image_union]
  exact union_union_union_comm ..

theorem in_touches (Q : Finset (Point N)) : Q ⊆ touches h hu hw Q := subset_union_left

theorem touched_apart (hd : Disjoint (touches h hu hw Q) (touches h hu hw Q')) :
    Disjoint Q Q' := hd.mono (in_touches h hu hw _) (in_touches h hu hw _)

theorem incident_apart (hd : Disjoint (touches h hu hw Q) (touches h hu hw Q')) :
    Disjoint (Layout.incident (station h hu hw N) (fullCells s r Q))
      (Layout.incident (station h hu hw N) (fullCells s r Q')) := by
  let G := station h hu hw N
  refine disjoint_left.mpr fun i hi hi' => ?_
  have ha : G.l i ∈ G.ends i := by simp [Links.ends]
  exact disjoint_left.mp (full_apart (s:=s) (r:=r) hd)
    (touched_cover h hu hw Q (mem_biUnion.mpr ⟨i,hi,ha⟩))
    (touched_cover h hu hw Q' (mem_biUnion.mpr ⟨i,hi',ha⟩))

theorem border_split (hd : Disjoint (touches h hu hw Q) (touches h hu hw Q')) :
    touches h hu hw (Q ∪ Q') \ (Q ∪ Q') =
      (touches h hu hw Q \ Q) ∪ (touches h hu hw Q' \ Q') := by
  rw [touches_union]
  exact joint_sdiff hd (in_touches h hu hw _) (in_touches h hu hw _)

end Atlas

end Exciton
