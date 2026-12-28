module

public import Exciton.ShoreSets

/-! A local history reads only exchange times incident to its occupied cells. -/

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
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

theorem portion_local (hN : ∀ i, 3 ≤ N i)
    (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N))
    {S T : Finset (Beats (Event N) n₀)}
    (he : ∀ p ∈ Census.nearby (ear n₀) (touches h hu hw (markedCells h hu hw I R)),
      p ∈ S ↔ p ∈ T) : D.portion I R S = D.portion I R T := by
  apply (building h hu hw N).run_invariant
  rintro p (o|⟨o,i⟩) hi ha
  · apply he
    refine mem_biUnion.mpr ⟨o,register_mem.mp hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro hz
    exact ha ((shoot_local hN s r D.width o p.2).trans (by rw [hz]; rfl))
  exact (ha (shoot_clear D.width o i p.2)).elim

@[simp] theorem portion_empty (S : Finset (Beats (Event N) n₀)) : D.portion ∅ ∅ S = 1 := by
  have hc : markedCells h hu hw (N:=N) ∅ ∅ = ∅ := by simp [markedCells,cellsOf,footprint]
  have he : touches h hu hw (N:=N) ∅ = ∅ := by
    have hi : Layout.incident (station h hu hw N) ∅ = ∅ := by ext; simp [in_incident]
    simp [touches,fullCells,hi,cellsOf,footprint]
  have hr : registers s r (N:=N) ∅ = ∅ := by ext; simp
  have hx : D.edge ∅ = 1 := by
    have hf : fullCells s r (N:=N) ∅ = ∅ := by simp [fullCells]
    have hp (V : ∀ i : BlockId s r N, Mat (Register i)) :
        Partitioned.slice ∅ V = 1 := by simp [Partitioned.slice,tensor_one]
    simp [edge,edgeRead,innerRead,hf,subSource,he,hr,hp]
  have ha : D.replacement ∅ ∅ = 0 := by
    rw [replacement,revise,show fullCells s r (N:=N) ∅ = ∅ by simp [fullCells],
      amendments_empty]
  simp only [portion,hc,he,hr,hx,ha,show fullCells s r (N:=N) ∅ = ∅ by simp [fullCells]]
  exact (building h hu hw N).run_empty ..

end Scene

end Atlas

end Exciton
