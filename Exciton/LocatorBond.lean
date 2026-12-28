module

public import Exciton.LocatorScreen

/-! Angular dependence of a normalized polymer is confined to its cells and the endpoints of incident clocks. -/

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

def fringe (B : Finset (Point N)) := B ∪ nearby adjacent B

theorem turn_pulse (he : D.agrees φ (fringe B)) {p : Beats (Event N) n₀}
    (hp : p ∈ nearby (ear n₀) B) (Q : Finset (Point N)) :
    pulse (factorAt D.fees n₀) (D.regular n₀) Q p =
    pulse (factorAt (D.turnTo φ).fees n₀) ((D.turnTo φ).regular n₀) Q p := by
  refine congrArg (_ * ·) (prod_congr rfl fun o _ => ?_)
  by_cases ho : p ∈ ear n₀ o
  · have hh : o ∈ fringe B := by
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      rcases (hears_iff ..).mp ho with rfl | rfl <;>
        rcases (hears_iff ..).mp hp with rfl | rfl
      · exact mem_union_left _ hi
      · exact mem_union_right _ (covers hi (ear_pair p.2).2)
      · exact mem_union_right _ (covers hi (ear_pair p.2).1)
      exact mem_union_left _ hi
    simp only [regular,display,turnTo,he o hh,width,center]
  have hh : hear o p.2 = none := by simpa [ear] using ho
  simp [regular,display,hh,nameOf]

theorem turn_cluster (he : D.agrees φ (fringe B)) (n : ℕ) :
    D.cluster n B = (D.turnTo φ).cluster n B := by
  have hl : D.agrees φ B := fun o ho => he o (mem_union_left _ ho)
  have hb : ∏ o ∈ B, D.leading o = ∏ o ∈ B, (D.turnTo φ).leading o := by
    refine prod_congr rfl fun o ho => ?_
    simp only [leading,prior,lead,banks,turnTo,driverAt,clock,hl o ho]
  rw [cluster,cluster,unitize,unitize,hb,correction,correction,Fragments.activity,Fragments.activity]
  refine congrArg (· / ∏ o ∈ B, (D.turnTo φ).leading o) (congrArg₂ (· / ·) ?_ ?_)
  · refine sum_congr rfl fun S hs => ?_
    rw [item,item,D.turn_combined hl]
    exact congrArg (· * _) (prod_congr rfl fun p hp =>
      D.turn_pulse he (mem_powerset.mp hs hp) _)
  exact prod_congr rfl fun p hp => congrArg (1 + ·) (D.turn_pulse he hp _)

end Scene

end Atlas

end Exciton
