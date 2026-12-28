module

public import Exciton.JettyTotal

/-! Simultaneous auxiliary phase bounds for the two fixed particle numbers. -/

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

variable (hd : Fintype.card (Axis d) = 2) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
include hd hr hg hs D hb hw'

theorem mesh_layer (hp : phaseRoom ψ) (i j : Point N) (b₁ b₂ : Bool) :
    ∀ᶠ m : ℕ in atTop, MeshBound m (q.weightAt hN hp)
      (q.pairWeight hN hp i j b₁ b₂) (2*branchFactor i j) := by
  have he : q.weightAt hN hp =
      lowWeight P.coupling (side s r) (q.basin hN hp).low := by
    funext t
    rw [weightAt,energy,hr,lowWeight,q.minimum_slope hN hp]
  unfold pairWeight
  rw [he]
  exact D.mesh hd hw' hb (q.centered_layers hN hr hg hp)
    (q.transmit hN hp hs hg i j b₁ b₂) (side s r)

variable (ht : tested h hu hw 0 (N:=N) P.m P.β P.v P.κ₀ P.a P.F γ)
include ht

theorem mesh_pair (hi : i ≠ j) (b₁ b₂ : Bool) :
    ∀ᶠ m : ℕ in atTop, 1/(2*(2*branchFactor i j)) ≤
      (measuredMean h hu hw 0 P.m P.β P.v P.κ₀ m i j b₁ b₂).re := by
  let n := Fintype.card (Sites s r N) + 1
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  have he := mesh_sum (fun l : Fin n =>
    q.mesh_layer hN hd hr hg hs D hb hw' (room_mesh l) i j b₁ b₂)
  filter_upwards [he,eventually_gt_atTop 0] with m hm hm'
  let : NeZero m := ⟨hm'.ne'⟩
  rw [measuredMean,ht.mean]
  refine hm.mean ht.positive (q.angular_pos hN n).le ?_ ?_ ?_
  · unfold branchFactor Boreas.Vortex.expense Glaze.upkeep
    positivity
  · intro t
    exact hr ▸ q.density_above hN hn hs hg t
  intro t
  have hh := q.pair_total hN hn hs hi b₁ b₂ t
  rw [hr] at hh
  exact hh

end Settings
end Tide
end Atlas
end Exciton
