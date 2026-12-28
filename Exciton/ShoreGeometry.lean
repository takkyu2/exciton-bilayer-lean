module

public import Exciton.ShoreSets
public import Exciton.ReadAdjacent

/-! Every actual microscopic contact lies in one cell or joins neighboring cells, including dimers. -/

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

def cellStep (x y : Point N) := x = y ∨ (y ∈ adjacent x ∧ x ∈ adjacent y)

theorem contact_step (i : BayPair h hu hw N) :
    cellStep ((station h hu hw N).l i).2 ((station h hu hw N).r i).2 := by
  let e : BayEdge h hu hw N := exampleEdge i
  change cellStep ((building h hu hw N).label e.val.1).2
    ((building h hu hw N).label (tip e.val)).2
  rw [Tile.label,Tile.label]
  obtain ⟨⟨x,k⟩,he⟩ := e
  change cellStep (cell (side s r) N x) (cell (side s r) N (tip (x,k)))
  rw [cell_tip]
  split
  · refine Or.inr ⟨mem_union_left _ (mem_image.mpr ⟨k,mem_univ _,rfl⟩),
      mem_union_right _ (mem_image.mpr ⟨k,mem_univ _,?_⟩)⟩
    simp [Torus.tip]
  exact Or.inl rfl

theorem ends_step {i : BayPair h hu hw N} {a b : Place s r N}
    (ha : a ∈ (station h hu hw N).ends i) (hb : b ∈ (station h hu hw N).ends i) :
    cellStep a.2 b.2 := by
  have hh := contact_step h hu hw i
  simp only [Links.ends,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact Or.inl rfl
  · exact hh
  · exact hh.imp Eq.symm And.symm
  exact Or.inl rfl

theorem touches_step {o : Point N} (ho : o ∈ touches h hu hw Q) :
    ∃ y ∈ Q, cellStep y o := by
  rcases mem_union.mp ho with ho | ho
  · exact ⟨o,ho,Or.inl rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
  obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
  obtain ⟨b,hb,hb'⟩ := in_incident.mp hi
  exact ⟨b.2,on_board.mp hb,ends_step h hu hw hb' ha⟩

end Atlas

end Exciton
