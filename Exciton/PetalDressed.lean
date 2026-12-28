module

public import Exciton.PetalMarked

/-! Packaging the microscopic fixed-grid sum with zero weight on forbidden pairs. -/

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

theorem as_dressed (n : ℕ) :
    D.board n = dressed (occupied h hu hw) D.contribution (factorAt D.fees n) D.exterior := by
  rw [board,dressed,← (Finset.sumEquiv.symm.toEquiv).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun I _ => ?_
  have he : ((footprint (station h hu hw N) I)ᶜ).powerset =
      univ.filter (fun R : Finset (Place s r N) => R ⊆ (footprint (station h hu hw N) I)ᶜ) := by
    ext; simp
  rw [he,sum_filter]
  refine sum_congr rfl fun R _ => ?_
  change _ = ∑ S : Finset (Beats (Event N) n), (∏ p ∈ S, factorAt D.fees n p) *
    (D.contribution (I.disjSum R) S * ∏ o ∈ (occupied h hu hw (I.disjSum R))ᶜ, D.exterior S o)
  by_cases ha : R ⊆ (footprint (station h hu hw N) I)ᶜ
  · simp only [ha,ite_true,contribution,admissible,occupied,toLeft_disjSum,toRight_disjSum]
    rfl
  simp [ha,contribution,admissible]

end Scene

end Atlas

end Exciton
