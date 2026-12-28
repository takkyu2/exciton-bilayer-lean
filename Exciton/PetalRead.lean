module

public import Exciton.PetalMarked

/-! The exterior of a microscopic mark uses the ordinary tree and its actual bank trace. -/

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

def regular (n : ℕ) (o : Point N) (p : Beats (Event N) n) :=
  display D.width D.θ D.center o p.2

def discrepancy (n : ℕ) (S : Finset (Beats (Event N) n)) (o : Point N) :=
  mismatch D.driverAt D.width D.C D.clock D.θ D.order S D.center o * D.banks o

def leading (o : Point N) := prior h hu hw D.C D.θ D.a D.F D.z o * D.banks o

def combined (n : ℕ) :=
  groupSum (occupied h hu hw) D.contribution (D.discrepancy n)

def correction (n : ℕ) :=
  activity (ear n) (factorAt D.fees n) (D.regular n) (D.combined n)

def freePart (n : ℕ) := freeClocks (factorAt D.fees n) (D.regular n) univ

theorem difference (n : ℕ) (S : Finset (Beats (Event N) n)) (o : Point N) :
    D.discrepancy n S o = D.exterior S o - D.leading o * ∏ p ∈ S, D.regular n o p := by
  simp only [discrepancy,mismatch,exterior,regular,leading,prior,width,center,clock,driverAt]
  ring

theorem exterior_support (hN : ∀ i, 3 ≤ N i) (n : ℕ) :
    Supported (ear n) (D.regular n) (D.discrepancy n) := by
  have hs := supported_read hN D.driverAt D.width D.C D.clock D.θ D.order D.center n
  exact ⟨hs.1,fun o S T ht => congrArg (· * D.banks o) (hs.2 o S T ht)⟩

theorem combined_local (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (n : ℕ) :
    Joint adjacent (ear n) (D.combined n) :=
  joint_group (occupied_cover h hu hw) (D.marked hN hd n) (D.exterior_support hN n)

end Scene

end Atlas

end Exciton
