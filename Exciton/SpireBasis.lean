module

public import Exciton.SpireSum

/-! All angular dependence of the microscopic reference norm is a single cosine cost. -/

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

variable {j : Point N} {x y x' y' : ℂ}

def coupling : Axis d → ℝ := faceTotal h hu hw P.a P.κ₀

def energy (t : Point N → ℝ) := spinCost (side s r) P.coupling P.ρ t

def constantMass (hN : ∀ i, 3 ≤ N i) :=
  ‖P.basisValue hN (realLift 0)‖ * Real.exp (P.energy 0)

theorem scale_mass (t : Point N → ℝ) :
    ‖P.basisValue hN (realLift t)‖ = P.constantMass hN * Real.exp (-P.energy t) := by
  have he := P.ref_turn hN (realLift 0) (realLift t) (noneAt N) 0 0
  rw [adjustment,symbol,none_label,one_mul,cosineField,cosineField,cost_change] at he
  change P.basisValue hN (realLift t) =
    Complex.exp (Complex.ofReal (P.energy 0-P.energy t)) * P.basisValue hN (realLift 0) at he
  rw [he,norm_mul,Complex.norm_exp,Complex.ofReal_re,constantMass,sub_eq_add_neg,Real.exp_add]
  ring

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem mass_pos : 0 < P.constantMass hN := by
  exact mul_pos (norm_pos_iff.mpr (q.basic hN (by simp [realLift]))) (Real.exp_pos _)

end Settings
end Tide

end Atlas

end Exciton
