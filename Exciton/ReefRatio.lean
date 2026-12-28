module

public import Exciton.ReefMatch
public import Exciton.ReefMark
public import Exciton.LustreWeight
public import Exciton.HaloComplete
public import Exciton.CrestWell

/-! The exact microscopic normalization at a trial source and at the bottom. -/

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

variable (P : Tide h hu hw N)

def areaScale := area (sizeR N) (Real.pi*P.W)

def ratioAt (ψ : ℂ) (t : Point N → ℝ) (a : ℝ) :=
  P.intensity hN ψ t / (P.areaScale * Real.exp a)

def branchShare (ψ : ℂ) (ξ : ℝ) (t : Point N → ℝ) :=
  P.ratioAt hN ψ t (P.reduced hN (noneAt N) ψ ξ t)

def fluid (ψ : ℂ) (ξ : ℝ) := extendMass (P.branchShare hN ψ ξ)

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q hN

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

theorem areaScale_pos (hp : phaseRoom ψ) : 0 < P.areaScale :=
  area_pos (q.profile_real hN 0 hp).positive (q.profile_real hN 0 hp).arc_radius

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem ratioAt_eq (t : Point N → ℝ) (a : ℝ) :
    P.ratioAt hN ψ t a = share (P.line hN (realLift t) (noneAt N) ψ) (sizeR N) P.W a := by
  rw [ratioAt,Glide.share,← show P.sectorArc hN t ψ (noneAt N) =
    Glide.arc (P.line hN (realLift t) (noneAt N) ψ) (Real.pi*P.W) 0 from rfl,
    ← q.intensity_eq hN hp hs,Complex.norm_real,Real.norm_of_nonneg (q.intensity_pos hN hp hs _).le]
  rfl

theorem branchShare_eq (t : Point N → ℝ) (ξ : ℝ) :
    P.branchShare hN ψ ξ t = share (P.line hN (realLift t) (noneAt N) ψ) (sizeR N) P.W
      (height (P.line hN (realLift t) (noneAt N) ψ) ξ) := by
  rw [branchShare,q.ratioAt_eq hN hp hs,q.height_eq hN]

theorem branchShare_nn (ξ : ℝ) (t : Point N → ℝ) : 0 ≤ P.branchShare hN ψ ξ t := by
  rw [q.branchShare_eq hN hp hs]
  exact share_nonneg (q.profile_real hN t hp) _

theorem branchShare_cap (hx : |ξ| ≤ 1/4) (t : Point N → ℝ) : P.branchShare hN ψ ξ t ≤ 3/2 := by
  rw [q.branchShare_eq hN hp hs]
  exact (q.profile_real hN t hp).share_cap (q.profile_pos hN t hp) hs hx

theorem ratioAt_low (t : Point N → ℝ) :
    |P.ratioAt hN ψ t ((q.basin hN hp).low (slope t)) - 1| ≤ 2053*γ := by
  rw [q.ratioAt_eq hN hp hs,q.minimum_slope hN hp]
  exact (q.profile_real hN t hp).share_bottom (q.profile_pos hN t hp) hs

end Settings
end Tide
end Atlas
end Exciton
