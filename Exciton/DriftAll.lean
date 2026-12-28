module

public import Exciton.DriftFar
public import Exciton.ChorusAll

/-! From a fixed-number cell contrast to every microscopic pair on the full nearest-neighbor graph. -/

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

theorem cubic_pairs (hd : Fintype.card (Axis d) = 3) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (ht : tested h hu hw 0 (N:=N) P.m P.β P.v P.κ₀ P.a P.F γ)
    (hm : P.m ≤ Fintype.card (Sites s r N)) (hv : TwoValues (specimen h w P.v N) w P.v)
    (hk : 0 < P.κ₀) {β₀ : ℝ} (hβ : 0 < β₀) (hβ' : β₀ ≤ P.β) (x y : Sites s r N) :
    lowerScale d h β₀ U w P.v P.κ₀ (1/2) ≤
      (G (grid (specimen h w P.v N)) P.m U P.β 0 x y).re := by
  let L := 2*Fan.count (Arm d) r+1
  have hL : 2*Fan.count (Arm d) r < L := Nat.lt_succ_self _
  have ha : ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
      angularTest h hu hw 0 P.β P.v P.κ₀ P.m θ P.a P.F γ :=
    fun θ hθ => (ht θ hθ).1
  have hu' (o u : Point N) (ho : o ≠ u) : ∃ b c,
      (1/2:ℝ) / (1 + (distance o u:ℝ))^(0:ℝ) ≤
        (measuredMean h hu hw 0 P.m P.β P.v P.κ₀ L o u b c).re := by
    refine ⟨true,true,?_⟩
    rw [Real.rpow_zero,div_one,(observed_contrast h hu hw hN ha hL hm ho true true).1]
    exact q.contrast_far hN hd hr hg hs D hb hw' ht hm ho
  have hh := chorus_all h hu hw hN ha hL hm hv hk hβ hβ'
    (by norm_num : (0:ℝ) ≤ 1/2) (le_refl (0:ℝ)) hu' x y
  simpa only [zero_mul,Real.rpow_zero,div_one] using hh

end Settings
end Tide
end Atlas
end Exciton
