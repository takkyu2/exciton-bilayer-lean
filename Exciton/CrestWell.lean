module

public import Exciton.CrestBase
public import Exciton.CrestPieces

/-! Uniform strong convexity for the full extension in the common source. -/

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


theorem basin (hp : phaseRoom ψ) :
    Basin (spread (P.reduced hN (noneAt N) ψ)) (toll (81920*γ))
      (Fintype.card (Point N)) (Trails.pull (Axis d) (640*γ)) := by
  have hf := q.profile_real hN 0 hp
  have hγ := q.pos
  have hc : 0 ≤ 640*γ := by positivity
  have ha := q.full_round hN hp
  refine ⟨hf.positive,by unfold Trails.pull; positivity,?_,?_,?_,?_⟩
  · intro A
    have hb : ContinuousOn (fun x : ℝ => P.reduced hN (noneAt N) ψ x 0) zone := by
      simp_rw [← q.height_eq hN]
      exact hf.central_cont
    exact hb.add (ha.varying hc A)
  · intro x u hx hu A
    refine ha.well hc (by linarith [q.upper]) ?_ hx hu A
    intro y v hy hv
    simp only [← q.height_eq hN]
    exact hf.central_curve hy hv
  · exact fun _ _ hx hy => ha.mixed hc hx hy
  exact fun _ hx => (q.branch_extend hN hp hx).regular

theorem minimum_slope (hp : phaseRoom ψ) (t : Point N → ℝ) :
    (q.basin hN hp).low (slope t) = (q.profile_real hN t hp).bottom := by
  let b := q.basin hN hp
  let hf := q.profile_real hN t hp
  have he (ξ : ℝ) (hx : |ξ| ≤ 1/4) :
      spread (P.reduced hN (noneAt N) ψ) ξ (slope t) =
        height (P.line hN (realLift t) (noneAt N) ψ) ξ :=
    (q.branch_extend hN hp hx).exact_on t |>.trans (q.height_eq hN _ _ _).symm
  apply le_antisymm
  · exact (b.below (slope t) hf.central).trans_eq (he _ hf.central)
  have hh := hf.rise (b.small (slope t))
  rw [Basin.low,he _ (b.small (slope t))]
  exact (le_add_of_nonneg_right (by positivity)).trans hh

end Settings
end Tide

end Atlas

end Exciton
