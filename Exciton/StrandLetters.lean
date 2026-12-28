module

public import Exciton.StrandLimit

/-! A change of letters away from a patch leaves its joint insertion unchanged. -/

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

def lettersAt (C : Point N → Option Letter) : Scene h hu hw N := {D with C}

theorem collect_letters (he : ∀ o ∈ Q, D.C o = C o) :
    (reports_letters h hu hw D.width D.C).collect Q =
      (reports_letters h hu hw D.width C).collect Q := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert o Q ho ih =>
    rw [Reports.collect_insert _ ho,Reports.collect_insert _ ho,ih
      (fun i hi => he i (mem_insert_of_mem hi)),physicalLetters,physicalLetters,
        he o (mem_insert_self _ _)]

theorem start_letters (he : ∀ o ∈ Q, D.C o = C o) :
    Partitioned.slice (registers s r Q) D.start =
    Partitioned.slice (registers s r Q) (D.lettersAt C).start := by
  unfold Partitioned.slice
  refine congrArg tensor ?_
  funext j
  by_cases hj : j ∈ registers s r Q
  · rw [ite_eq_left hj,ite_eq_left hj]
    have hh := he _ (register_mem.mp hj)
    rcases j with o|i
    · simp only [registerHome] at hh
      simp only [start,lettersAt,width,clock,initialRead,observe,hh]
    rfl
  rw [ite_eq_right hj,ite_eq_right hj]

theorem edge_letters (he : ∀ o ∈ touches h hu hw Q, D.C o = C o) :
    D.edge Q = (D.lettersAt C).edge Q := by
  have hh : D.interior Q = (D.lettersAt C).interior Q := by
    rw [interior,innerRead,D.collect_letters (fun i hi => he i (in_touches h hu hw Q hi))]
    rfl
  exact congrArg₂ (fun A B => A ⊗ₖ B) hh (D.start_letters
    (Q:=touches h hu hw Q \ Q) (fun i hi => he i (mem_sdiff.mp hi).1))

theorem same_contribution (he : ∀ o ∈ occupied h hu hw P, D.C o = C o)
    (S : Finset (Beats (Event N) n₀)) :
    D.contribution P S = (D.lettersAt C).contribution P S := by
  simp only [contribution,portion,D.edge_letters he]
  rfl

end Scene

end Atlas

end Exciton
