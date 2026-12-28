module

public import Exciton.CrestRound
public import Exciton.CrestBend

/-! The same family of paths at every source for the exact microscopic ratio. -/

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

open Trails
variable {ξ η₀ : ℝ}

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem full_round (hp : phaseRoom ψ) :
    FullRound (P.reduced hN (noneAt N) ψ) (640*γ) :=
  fun i k => q.branch_round hN hp i _ k

theorem piece (hp : phaseRoom ψ) (hx : |ξ| ≤ 1/4)
    (i : Point N) (B : Finset (Point N)) (k : ℕ) :
    SmallPiece Torus.distance i k (81920*γ)
      (withLayer (P.reduced hN (noneAt N) ψ) Torus.distance i B k ξ) := by
  have hz : ‖(ξ:ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have hr := P.rigid hN none_clear ψ ξ
  have hc := P.reduced_cycle hN (noneAt N) ψ ξ
  obtain ⟨ha,hb⟩ := q.halos hN none_clear hp hz i B k
  have he : 128*haloCost γ k = 81920*γ*(1/16:ℝ)^k := by unfold haloCost; ring
  refine ⟨layer_rigid hc hr i B k,layer_cycle hc i B k,
    fun _ _ => layer_bound (distance_same i),?_,?_⟩
  · rw [← he]
    exact fun t => (ha t).trans (by linarith [halo_cost_nn q.pos.le k])
  rw [← he]
  exact hb

theorem branch_extend (hp : phaseRoom ψ) (hx : |ξ| ≤ 1/4) :
    Extends (81920*γ) (P.reduced hN (noneAt N) ψ ξ)
      (spread (P.reduced hN (noneAt N) ψ) ξ) :=
  widen (by linarith [q.pos]) (P.rigid hN none_clear ψ ξ) fun i k => q.piece hN hp hx i _ k

end Settings
end Tide

end Atlas

end Exciton
