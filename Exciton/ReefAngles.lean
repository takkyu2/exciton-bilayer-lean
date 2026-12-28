module

public import Exciton.ReefRatio

/-! The scalar insertion is Lipschitz up to one negligible uniform error. -/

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

theorem disk_change (hp : phaseRoom ψ) (ha : Wound A t) (hb : Wound B u) (hz : ‖z‖ ≤ 2) :
    |height (P.line hN (realLift t) (noneAt N) ψ) z -
      height (P.line hN (realLift u) (noneAt N) ψ) z| ≤
      10^20*γ * ∑ e, |A e - B e| + γ := by
  rw [q.height_eq hN,q.height_eq hN]
  have he := q.pos
  have ht := wound_change (by positivity) (q.decomposition hN none_clear hp hz) ha hb
  apply ht.trans
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (by positivity)) he.le
  have hv : Trails.volume (Axis d) ≤ 343 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) (dim_le d)).trans_eq (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (volume_nn _) hv 3) he.le,he]

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem trial_change (hg : γ ≤ 1/10^94) (hx : |ξ| ≤ 1/4) (ha : Wound A t) (hb : Wound B u) :
    |P.branchShare hN ψ ξ t - P.branchShare hN ψ ξ u| ≤
      Boreas.Vortex.discrepancy A B + 640*γ/Real.sqrt (sizeR N) := by
  have he := q.pos
  rw [q.branchShare_eq hN hp hs,q.branchShare_eq hN hp hs]
  refine (share_compare (q.profile_real hN u hp) (q.profile_real hN t hp)
    (P.profile_reflect hN _ hp) (P.profile_reflect hN _ hp) hx (by positivity)
    (fun _ hz => q.disk_change hN hp ha hb hz) hs).trans ?_
  unfold Boreas.Vortex.discrepancy diluted
  rw [← mul_sum,div_mul_eq_mul_div,← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hl : 0 ≤ ∑ e, |A e - B e| := by positivity
  linarith only [mul_le_mul_of_nonneg_right hg hl,hl]

theorem fluid_near (hg : γ ≤ 1/10^94) (hx : |ξ| ≤ 1/4) (ha : Wound A t) :
    |P.fluid hN ψ ξ A - P.branchShare hN ψ ξ t| ≤ 640*γ/Real.sqrt (sizeR N) :=
  extendMass_near (q.branchShare_cap hN hp hs hx) (q.branchShare_nn hN hp hs ξ)
    (by have := q.pos; positivity) ha (fun _ _ hb => q.trial_change hN hp hs hg hx hb ha)

end Settings
end Tide
end Atlas
end Exciton
