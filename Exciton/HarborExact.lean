module

public import Exciton.HarborMicro

/-! Every microscopic pair meets the common-source and true-value requirements simultaneously. -/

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

theorem transmit (hg : γ ≤ 1/10^94) (i j : Point N) (b₁ b₂ : Bool) :
    Transmission i j (P.reduced hN (noneAt N) ψ) (q.basin hN hp).low (q.chargedAt hN hp i j b₁ b₂) := by
  refine ⟨q.chargedAt_bound hN hp hs i j b₁ b₂,fun ξ hx => ⟨_,_,_,
    q.mass_readings hN hp hs hg hx i j b₁ b₂,fun A t ha => ?_,fun A t ha => ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.fluid_above hN hp hs hx ha)
      (Real.exp_pos _).le)
    rw [q.share_wound hN hp hx ha,mul_comm (99/100:ℝ)]
    have hl := low_turn (q.basin hN hp) (fun x hx => (q.branch_extend hN hp hx).shift)
    rw [ha.eval hl]
    exact mul_le_mul_of_nonneg_left (q.ratioAt_range hN hp hs t).1 (Real.exp_pos _).le
  rw [q.jointAt_eq hN hp hs hg hx ha,chargedAt,mul_left_comm,mul_left_comm
    (Real.exp ((q.basin hN hp).low A):ℂ),← Complex.ofReal_mul,← Complex.ofReal_mul,
    q.share_wound hN hp hx ha]

end Settings
end Tide
end Atlas
end Exciton
