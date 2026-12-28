module

public import Exciton.EchoCross
public import Exciton.LocatorTurn

/-! Distances measured on the periodic lattice of cells and local data for a polymer. -/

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

open Census Fragments
variable {P P' : Finset (BayPair h hu hw N ⊕ Place s r N)}
open scoped Classical

open Reservoir Knots
variable {K ε η ε' : ℝ}
variable {φ : BlockId s r N → ℂ}

variable {i : Point N} {k₀ : ℕ}

theorem step_to (i : Point N) (hj : o' ∈ adjacent o) :
    distance i o' ≤ distance i o + 1 := by
  rcases mem_union.mp hj with h₁|h₁ <;> obtain ⟨j,_,rfl⟩ := mem_image.mp h₁
  · exact (distance_step i o j).1
  simpa [Torus.tip] using (distance_step i (o - Torus.unit N j) j).2

def withinDisk (i : Point N) (k₀ l : ℕ) (o : Point N) := distance i o + l ≤ k₀ + 1

theorem disk (i : Point N) (k₀ : ℕ) : Buffer adjacent (withinDisk i k₀) where
  weaken := by unfold withinDisk; intros; omega
  step := by
    intro k o o' h ht
    unfold withinDisk at *
    have := step_to i ht
    omega

theorem disk_initial (k₀ : ℕ) (ho : o ∈ insert i (adjacent i)) : withinDisk i k₀ k₀ o := by
  unfold withinDisk
  rcases mem_insert.mp ho with rfl|ho
  · simp
  have hh := step_to i ho
  rw [distance_same] at hh
  omega

theorem disk_fringe (hB : ∀ o ∈ B, withinDisk i k₀ 1 o) (ho : o ∈ fringe B) :
    distance i o ≤ k₀+1 := by
  unfold withinDisk at hB
  rcases mem_union.mp ho with ho|ho
  · specialize hB _ ho
    omega
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp ho
  have ht := step_to i h
  specialize hB _ hj
  omega

def alter (φ : BlockId s r N → ℂ) (C : Point N → Option Letter) := (D.turnTo φ).lettersAt C

theorem agree_cluster
    (ht : ∀ o ∈ fringe B, D.θ (spineId s r o) = φ (spineId s r o))
    (hc : ∀ o ∈ B, D.C o = C o) (n : ℕ) : D.cluster n B = (D.alter φ C).cluster n B := by
  rw [alter,D.turn_cluster (φ:=φ) (B:=B) ht]
  exact (D.turnTo φ).cluster_same hc n

theorem agree_disk
    (ht : ∀ o, distance i o ≤ k₀+1 → D.θ (spineId s r o) = φ (spineId s r o))
    (hc : ∀ o, distance i o ≤ k₀+1 → D.C o = C o) (n : ℕ) :
    alike (D.cluster n) ((D.alter φ C).cluster n) (withinDisk i k₀) :=
  fun _ hs => D.agree_cluster (fun o ho => ht o (disk_fringe hs ho))
    (fun o ho => hc o (disk_fringe hs (mem_union_left _ ho))) n

theorem agree_off
    (ht : ∀ o, o ≠ i → D.θ (spineId s r o) = φ (spineId s r o))
    (hc : ∀ o, o ≠ i → D.C o = C o) (n : ℕ) (B : Finset (Point N))
    (hd : Disjoint (insert i (adjacent i)) B) :
    D.cluster n B = (D.alter φ C).cluster n B := by
  have hi : i ∉ B := fun z => disjoint_left.mp hd (mem_insert_self ..) z
  refine D.agree_cluster (fun o ho => ht o ?_) (fun o ho => hc o (ne_of_mem_of_not_mem ho hi)) n
  rintro rfl
  rcases mem_union.mp ho with h₁|h₁
  · exact hi h₁
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp h₁
  exact disjoint_left.mp hd (mem_insert_of_mem (symmetric_adjacent h)) hj


end Scene

end Atlas

end Exciton
