module

public import Exciton.JettyPower
public import Exciton.JettyPair

/-! Uniform lower bound on all pairs of physical sites for the original planar hopping graph. -/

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

open Glaze

variable (hd : Fintype.card (Axis d) = 2) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (ht : tested h hu hw 0 (N:=N) P.m P.β P.v P.κ₀ P.a P.F γ)
    (hm : P.m ≤ Fintype.card (Sites s r N))
include hd hr hg hs D hb hw' ht hm

theorem planar_contrast {i j : Point N} (hi : i ≠ j) (b₁ b₂ : Bool) :
    (1/10:ℝ)/(1+(distance i j:ℝ))^cellPower ≤
      contrast h w U P.β P.v P.κ₀ P.m i j b₁ b₂ := by
  obtain ⟨m,hL,hf⟩ := ((eventually_gt_atTop (2 * Fan.count (Arm d) r)).and
    (q.mesh_pair hN hd hr hg hs D hb hw' ht hi b₁ b₂)).exists
  have ha : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
      angularTest h hu hw 0 P.β P.v P.κ₀ P.m θ P.a P.F γ :=
    fun θ hθ => (ht θ hθ).1
  rw [(observed_contrast h hu hw hN ha hL hm hi b₁ b₂).1] at hf
  exact (cell_factor i j).trans hf

theorem planar_pairs (hv : TwoValues (specimen h w P.v N) w P.v)
    (hk : 0 < P.κ₀) {β₀ : ℝ} (hβ : 0 < β₀) (hβ' : β₀ ≤ P.β) (x y : Sites s r N) :
    lowerScale d h β₀ U w P.v P.κ₀ (1/10) /
      (2 + (distance (cell (side s r) N x) (cell (side s r) N y):ℝ)) ^
        (cellPower * (16 ^ moves (side (d:=d) s r) : ℕ)) ≤
      (G (grid (specimen h w P.v N)) P.m U P.β 0 x y).re := by
  let L := 2*Fan.count (Arm d) r+1
  have hL : 2*Fan.count (Arm d) r < L := Nat.lt_succ_self _
  have ha : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
      angularTest h hu hw 0 P.β P.v P.κ₀ P.m θ P.a P.F γ :=
    fun θ hθ => (ht θ hθ).1
  refine chorus_all h hu hw hN ha hL hm hv hk hβ hβ'
    (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num [cellPower] : 0 ≤ cellPower) ?_ x y
  intro o u ho
  refine ⟨true,true,?_⟩
  rw [(observed_contrast h hu hw hN ha hL hm ho true true).1]
  exact q.planar_contrast hN hd hr hg hs D hb hw' ht hm ho true true

end Settings
end Tide
end Atlas
end Exciton
