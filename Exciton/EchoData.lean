module

public import Exciton.EchoDisk
public import Exciton.LocatorLine

/-! Group the angles and transverse insertions into site data on the full strip. -/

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

structure Data (N : Axis d → ℕ) where
  angle : Point N → ℂ
  letter : Point N → Option Letter
  strip : ∀ o, |(angle o).im| ≤ 1
  fine : clear letter

namespace Data
variable (A B : Data N)

def fixedAt (o : Point N) := A.angle o = B.angle o ∧ A.letter o = B.letter o

def localAt (i : Point N) := ∀ o, o ≠ i → A.fixedAt B o

def sameOn (i : Point N) (k₀ : ℕ) :=
  ∀ o, distance i o ≤ k₀+1 → A.fixedAt B o

def traceRatio (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ z : ℂ) :=
  P.curve hN A.angle A.letter ψ z

def scene (P : Tide h hu hw N) (ψ z : ℂ) := P.atPoint A.angle A.letter ψ z

theorem close (hh : A.sameOn B i k₀) (n : ℕ) (ψ z : ℂ) :
    alike ((A.scene P ψ z).cluster n) ((B.scene P ψ z).cluster n) (Scene.withinDisk i k₀) :=
  (A.scene P ψ z).agree_disk (φ:=copyAngle s r B.angle) (C:=B.letter)
    (fun o ho => (hh o ho).1) (fun o ho => (hh o ho).2) n

theorem far (hh : A.localAt B i) (ψ z : ℂ) (n : ℕ) (S : Finset (Point N))
    (hd : Disjoint (insert i (adjacent i)) S) :
    (A.scene P ψ z).cluster n S = (B.scene P ψ z).cluster n S :=
  (A.scene P ψ z).agree_off (φ:=copyAngle s r B.angle) (C:=B.letter)
    (fun o ho => (hh o ho).1) (fun o ho => (hh o ho).2) n S hd

end Data

end Tide

end Atlas

end Exciton
