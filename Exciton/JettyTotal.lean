module

public import Exciton.JettyMix
public import Exciton.LustreMeasure

/-! The inserted numerator survives canonical extraction without an additive error. -/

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

variable {n : ℕ} [NeZero n] (hn : Fintype.card (Sites s r N) < n)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hn hs

theorem pair_total (hi : i ≠ j) (b₁ b₂ : Bool) (t : Point N → ℝ) :
    density h hu hw P.ρ P.m P.β P.v P.κ₀ t *
      (detected h hu hw P.ρ P.m P.β P.v P.κ₀ i j b₁ b₂ (realLift t)).re =
      angularScale P hN n * ∑ l : Fin n, q.pairWeight hN (room_mesh l) i j b₁ b₂ t := by
  rw [q.density_branches hN hn t,q.pair_branches hN hn hs hi b₁ b₂ t,mul_assoc _ (∑ _, _),
    real_mix (fun l : Fin n => q.intensity_pos hN (room_mesh l) hs t)]
  have he : angularScale P hN n = P.constantMass hN /
      ((n:ℝ)*breadth P.W*Real.exp (P.β*(building h hu hw N).offset)) * P.areaScale := by
    rw [angularScale,areaScale,mul_comm _ (area _ _),← mul_div_assoc]
  rw [he,mul_assoc _ P.areaScale,mul_assoc]
  congr 1
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun l _ => (q.pair_scale hN (room_mesh l) i j b₁ b₂ t).symm

theorem density_above (hg : γ ≤ 1/10^94) (t : Point N → ℝ) :
    density h hu hw P.ρ P.m P.β P.v P.κ₀ t ≤
      2 * (angularScale P hN n * ∑ l : Fin n, q.weightAt hN (room_mesh l) t) := by
  have h₁ := (abs_le.mp (q.angular_sum hN hn hs t)).2
  have h₂ := mul_le_mul_of_nonneg_right (show 2053 * γ ≤ 1 by linarith only [hg])
    (mul_nonneg (q.angular_pos hN n).le
      (sum_nonneg (s:=univ) (f:=fun l : Fin n => q.weightAt hN (room_mesh l) t)
        (fun _ _ => (Real.exp_pos _).le)))
  linarith only [h₁,h₂]

end Settings
end Tide
end Atlas
end Exciton
