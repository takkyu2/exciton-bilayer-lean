module

public import Exciton.ReefAngles

/-! The mass times the exact two-end insertion at common source. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

namespace Tide
open Glide Reservoir Knots Boreas.Vortex Torus.Trails
variable (hN : ∀ i, 3 ≤ N i) {P : Tide h hu hw N} {K ε η γ : ℝ} {ψ z : ℂ}

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem trial_mark (hx : |ξ| ≤ 1/4) (t : Point N → ℝ) (i j : Point N) (b₁ b₂ : Bool) :
    P.branchShare hN ψ ξ t *
      ‖P.indicated hN t ψ (twinLetter i j b₁ b₂) -
       P.message hN (realLift t) ψ ξ (twinLetter i j b₁ b₂)‖ ≤
      984*γ/Real.sqrt (sizeR N) := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  rw [q.branchShare_eq hN hp hs,← q.message_eq hN ht]
  exact (q.profile_real hN t hp).share_mark (q.profile_pos hN t hp)
    (q.line_close hN ht (twin_clear i j b₁ b₂) hp i j (twin_support i j b₁ b₂))
    (P.line_smooth hN _ _ ψ) hs hx

theorem fluid_above (hx : |ξ| ≤ 1/4) (ha : Wound A t) :
    P.branchShare hN ψ ξ t ≤ P.fluid hN ψ ξ A :=
  extendMass_lower (q.branchShare_cap hN hp hs hx) ha

theorem fluid_size (hx : |ξ| ≤ 1/4) (b : Edge N → ℝ) :
    P.fluid hN ψ ξ b ∈ Set.Icc (0:ℝ) (3/2) :=
  extendMass_size (q.branchShare_cap hN hp hs hx) b

theorem fluid_bound (hx : |ξ| ≤ 1/4) :
    SlopeControl (diluted N) (P.fluid hN ψ ξ) :=
  extendMass_bound (q.branchShare_cap hN hp hs hx)

end Settings
end Tide
end Atlas
end Exciton
