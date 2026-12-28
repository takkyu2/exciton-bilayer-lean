module

public import Exciton.FloeCompact
public import Exciton.CrestWell
public import Exciton.UmberLine
public import Exciton.SpireMix

/-! Microscopic fixed-phase profiles provide every layer and curvature estimate for the compact integral. -/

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

theorem centered_layers (hr : P.ρ = 0) (hg : γ ≤ 1/10^94) (hp : phaseRoom ψ) :
    Centered (P.reduced hN (noneAt N) ψ) (640*γ) := by
  have hx := q.profile_real hN 0 hp
  obtain ⟨hc,hb,ha⟩ := center_shape (G:=P.reduced hN (noneAt N) ψ)
    hx (by linarith only [q.pos] : γ ≤ 640*γ) (fun x => q.height_eq hN 0 ψ x)
  refine ⟨⟨by linarith only [q.pos],dim_le d,by linarith only [hg],q.full_round hN hp,?_⟩,
    ?_,fun x _ => P.reduced_cycle hN _ _ _,fun _ hx => (q.branch_extend hN hp hx).shift,hc,hb,ha⟩
  · intro x h₁ i k
    rw [show 128*(640*γ) = 81920*γ by ring]
    exact q.piece hN hp h₁ i _ k
  intro x _ t
  rw [← q.height_eq hN,← q.height_eq hN,P.line_even hN hr t hp]

theorem compact_drop (hr : P.ρ = 0) (hg : γ ≤ 1/10^94) (hp : phaseRoom ψ)
    (D : CoolingData P.coupling) (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    {ρ : Axis d → ℝ} (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2) :
    let L := (q.basin hN hp).low
    compactZ (side s r) P.coupling ρ (-L) + compactZ (side s r) P.coupling (-ρ) (-L) ≤
      (2-1/130) * compactZ (side s r) P.coupling 0 (-L) :=
  D.suppression (by rw [dimension]; split <;> decide) hb hw'
    (q.centered_layers hN hr hg hp) (q.basin hN hp) ht

end Settings
end Tide
end Atlas
end Exciton
