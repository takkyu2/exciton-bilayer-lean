module

public import Exciton.HaloRatio

/-! Uniform and mixed-difference bounds under the circle average. -/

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

theorem halo_cost_nn (hg : 0 ≤ γ) (k : ℕ) : 0 ≤ haloCost γ k := by
  unfold haloCost
  positivity

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


omit hN in
theorem cheap (k : ℕ) : haloCost γ k ≤ 1/32 := by
  have hh : (1/16:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp := q.pos
  exact (mul_le_of_le_one_right (show 0 ≤ 640*γ by positivity) hh).trans (by linarith [q.upper])

theorem halos (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i : Point N) (B : Finset (Point N)) (k : ℕ) :
    (∀ t, |layerAt (P.reduced hN C ψ z₀) distance i B k t| ≤ 2*haloCost γ k) ∧
    FlatBound (layerAt (P.reduced hN C ψ z₀) distance i B k)
      (fun _ _ => 128*haloCost γ k) := by
  let f := P.atlasField hN C ψ z₀
  have hl : LiveField f := q.living hN hc hp hz
  have hr : Knots.Regular (logged f) := q.regular hN hc hp hz
  have hs := q.cheap k
  change (∀ t, |layerAt (logged f) distance i B k t| ≤ 2*haloCost γ k) ∧
    FlatBound (layerAt (logged f) distance i B k) _
  constructor
  · intro t
    rw [hr.mean]
    refine avg_bound fun c => ?_
    rw [← hl.rim_value]
    exact (hl.on_rim i B c k).read_bound (by linarith) (q.rim_bound hN hc hp hz i B c k) t
  apply hr.layer_flat
  intro c
  simp_rw [← hl.rim_value]
  exact (hl.on_rim i B c k).flat hs (q.rim_bound hN hc hp hz i B c k)

end Settings
end Tide

end Atlas

end Exciton
