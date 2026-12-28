module

public import Exciton.EchoAction
public import Exciton.EchoBilinear

/-! A uniform quadratic bound for real angle perturbations with no smallness restriction on their norm. -/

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

theorem row (hg : 0 ≤ γ) (i : Point N) : ∑ j, interaction γ i j ≤ 327680*γ :=
  (sum_le_sum (s:=univ) fun j _ => le_mul_of_one_le_left (interaction_nn hg i j)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=distance i j))).trans (interaction_sum hg i)

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem quadratic (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (t u v : Point N → ℝ) :
    let H := P.reduced hN C ψ z₀
    |(H (t+v+u) - H (t+v)) - (H (t+u) - H t)| ≤
      163840*γ*((∑ i, u i^2) + ∑ i, v i^2) := by
  intro H
  have ht (j : Point N) : ∑ i, interaction γ i j ≤ 327680*γ := by
    simp_rw [fun i => interaction_symm γ i j]
    exact row q.pos.le j
  refine ((q.flat hN hc hp hz).bilinear t u v).trans
    ((weighted_bound (interaction_nn q.pos.le) (row q.pos.le) ht).trans_eq ?_)
  ring

end Settings

end Tide

end Atlas

end Exciton
