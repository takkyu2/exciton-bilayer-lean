module

public import Exciton.ShoreJoint
public import Exciton.ReadExpense

/-! Fixed microscopic input at a single complex source, angle and exchange history. -/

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

structure Scene (N : Axis d → ℕ) [∀ i, NeZero (N i)] where
  ρ : Axis d → ℝ
  δ : BayPair h hu hw N → ℝ
  β : ℝ
  v : ℝ
  a : ℝ
  F : ℝ
  z : ℂ
  ψ : ℂ
  θ : BlockId s r N → ℂ
  C : Point N → Option Letter
  order : List (Event N)

namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

def width := (motif d).transverse s r hw hu D.a D.F
def center := tiltIndex hu hw d s r D.a D.F
def clock := readTime d s r D.a D.F D.z
def bias := ((D.a*D.F:ℝ):ℂ)/2
def driverAt := drivenHeat (N:=N) h hu hw D.a D.F
def jump := shoot (N:=N) s r D.width
def fees := fee (N:=N) h hu hw D.ρ D.width D.a
def start := initialRead D.width D.C D.clock D.θ
def interior := innerRead h hu hw D.width D.C D.clock D.ψ D.θ
def edge := edgeRead h hu hw D.width D.C D.clock D.ψ D.θ
def replacement (I : Finset (BayPair h hu hw N)) (Q : Finset (Point N)) :=
  revise h hu hw D.ρ D.δ (D.β*D.v^2) I Q D.bias D.bias

def banks (o : Point N) := ∏ i, bareRead D.driverAt D.clock (bankId o i)

def exterior (S : Finset (Beats (Event N) n₀)) (o : Point N) :=
  measured D.driverAt D.width D.C D.clock D.θ D.order S o * D.banks o

def portion (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N))
    (S : Finset (Beats (Event N) n₀)) :=
  let Q := markedCells h hu hw I R
  (building h hu hw N).patchRun (station h hu hw N)
    (bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N D.ρ))
    D.β D.v (fullCells s r Q) I R (registers s r (touches h hu hw Q)) (D.edge Q)
    (D.replacement I Q) D.driverAt D.jump D.order S

def subtotal (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) (n : ℕ) :=
  ∑ S : Finset (Beats (Event N) n), Clockwork.bill D.fees S *
    (D.portion I R S * ∏ o ∈ (touches h hu hw (markedCells h hu hw I R))ᶜ, D.exterior S o)

def board (n : ℕ) :=
  ∑ I : Finset (BayPair h hu hw N), ∑ R ∈ ((footprint (station h hu hw N) I)ᶜ).powerset,
    D.subtotal I R n

end Scene

end Atlas

end Exciton
