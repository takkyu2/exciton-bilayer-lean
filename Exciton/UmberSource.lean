module

public import Exciton.UmberMeter

/-! Reversal of the angular data and the counterflow twist at the same difference phase. -/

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


open Reservoir
variable {ψ : ℂ} {t₀ t₁ : Point N → ℝ}

theorem reverse_angle :
    -(cellAngle h hu hw N ρ) = cellAngle h hu hw N (-ρ) := by
  funext j
  simp [cellAngle,Tile.cellPhase]
  split <;> simp

theorem reverse_source (β v κ : ℝ) (m : ℕ) (t : Point N → ℝ) (C : Point N → Option Letter)
    (u : ℂ) (hp : ψ.im = 0) :
    conj (readSource h hu hw ρ β v κ m (realLift t) C u ψ) =
      readSource h hu hw (-ρ) β v κ m (realLift (-t)) C (conj u) ψ := by
  have he : bar (reading h hu hw κ (realLift t) C) = reading h hu hw κ (realLift (-t)) C := by
    rw [reading,reading,bar_mul,bar_meter,bar_word]
  have hi : interchange (Sites s r N) (bar (reading h hu hw κ (realLift t) C)) =
      bar (reading h hu hw κ (realLift t) C) := by rw [he,reading,map_mul,inter_meter,inter_word]
  have hh := (building h hu hw N).bar_heat (assign h hu hw N) (routes h hu hw N)
    (cellAngle h hu hw N ρ) β v hi m u hp
  rw [reverse_angle,he] at hh
  simp only [read_tag]
  exact hh


end Atlas

end Exciton
