module

public import Exciton.NettingPair
public import Exciton.ChorusTree

/-! The transverse word evaluates to the product of two actual sums of exciton insertions. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

theorem twin_word {o u : Point N} (ho : o ≠ u) (b c : Bool) (κ : ℝ) :
    wordInsertion h hu hw κ (twinLetter o u b c) =
      (κ • bare h hu hw o b true) * (κ • bare h hu hw u c false) := by
  let C := twinLetter o u b c
  let R := reports_letters h hu hw κ C
  have he (Q : Finset (Point N)) (hQ : ∀ i ∈ Q, i ≠ o ∧ i ≠ u) : R.collect Q = 1 := by
    induction Q using Finset.induction_on with
    | empty => exact R.collect_empty
    | @insert i Q hi ih =>
      obtain ⟨h₁,h₂⟩ := hQ i (mem_insert_self ..)
      rw [R.collect_insert hi,ih (fun j hj => hQ j (mem_insert_of_mem hj)),physicalLetters]
      rw [show C i = none from twin_support _ _ _ _ _ h₁ h₂,physicalLetter,Matrix.one_mul]
  let Q : Finset (Point N) := {o,u}
  have hout : R.collect Qᶜ = 1 := he _ fun i hi => by simpa [Q] using hi
  change R.collect univ = _
  rw [← union_compl Q,R.collect_union disjoint_compl_right,hout,Matrix.mul_one]
  unfold Q
  rw [R.collect_insert (by simpa using ho : o ∉ ({u} : Finset (Point N))),
    ← insert_empty_eq u,R.collect_insert (notMem_empty _),R.collect_empty,Matrix.mul_one]
  simp only [physicalLetters,C,twinLetter,ite_eq_right ho.symm,ite_true,physicalLetter]

def specimen (h : Wide s r) (w v : ℝ) (N : Axis d → ℕ) [∀ i, NeZero (N i)] :=
  repeatCell (side s r) N (motifHop h w v)

theorem angle_off :
    cellAngle h hu hw N 0 = 0 := by
  funext i
  simp [cellAngle,Tile.cellPhase]

include hN in
theorem trace_grid (m : ℕ) (β v : ℝ) (x y : Sites s r N) :
    G ((building h hu hw N).assemble (routes h hu hw N) v) m U β 0 x y =
    G (grid (specimen h w v N)) m U β 0 x y := by
  have he := (complete h hu hw d).as_full hN v 0 0
  change full ((building h hu hw N).assemble (routes h hu hw N) v) U 0 0 = _ at he
  simp only [specimen,motif_eq h hu hw d v,G,Exciton.Z,Exciton.heat,Exciton.H,he]

end Atlas

end Exciton
