module

public import Exciton.EchoMeter

/-! Holomorphic normalized readings on every allowed one-dimensional disk. -/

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

variable {f : ℂ → Point N → ℂ}

theorem diff_ref (C : Point N → Option Letter) (ψ z : ℂ)
    (hf : ∀ o, Differentiable ℂ (f · o)) :
    Differentiable ℂ fun t => (P.atPoint (f t) C ψ z).reference hN P.m := by
  have he := P.diff_cosine hf
  simp_rw [P.ref_turn hN 0 _ C ψ z,adjustment]
  exact ((P.diff_symbol C hf).mul ((he.sub_const _).cexp)).mul_const _

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem curve_ne (ht : ∀ o, |(θ₀ o).im| ≤ 1) (hc : clear C)
    (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) : P.curve hN θ₀ C ψ z₀ ≠ 0 :=
  q.data_ne hN ⟨θ₀,C,ht,hc⟩ hp hz

theorem analytic_line {S : Set ℂ} (hf : ∀ o, Differentiable ℂ (f · o))
    (ht : ∀ t ∈ S, ∀ o, |(f t o).im| ≤ 1) (hc : clear C)
    (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2) :
    DifferentiableOn ℂ (fun t => P.curve hN (f t) C ψ z₀) S := by
  refine (P.diff_read C ψ z₀ hf).differentiableOn.div
    (P.diff_ref hN C ψ z₀ hf).differentiableOn ?_
  intro t hₜ he
  apply q.curve_ne hN (ht t hₜ) hc hp hz
  rw [curve,Scene.ratio,he,div_zero]

end Settings

end Tide

end Atlas

end Exciton
