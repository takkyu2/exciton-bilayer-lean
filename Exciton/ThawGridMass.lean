module

public import Exciton.ThawMass
public import Exciton.ThawChart

/-! An exact finite-mesh trace identity with a single twist-independent factor. -/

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

open Rime
variable {ρ : Axis d → ℝ} {t : Point N → ℝ} {ξ μ : ℝ} {k : ℕ}

open Boreas.Vortex.Drift
variable {n m : ℕ}

theorem scale_retune (P : Tide h hu hw N) (ρ : Axis d → ℝ) (n : ℕ) :
    Settings.angularScale (P.retune ρ) hN n = Settings.angularScale P hN n := by
  rw [Settings.angularScale,P.mass_retune]
  rfl

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

theorem read_mass [NeZero n] (hn : Fintype.card (Sites s r N) < n)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
    (hm : 2*Fan.count (Arm d) r < m) (ρ : Axis d → ℝ) :
    gridAvg m (fun t => ∑ j : Fin n, (P.retune ρ).recorded hN (mesh n j) t) =
      microscopic h w N P.m P.v P.β U ρ / angularScale P hN n := by
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have ht := density_sum h hu hw hN ρ P.m P.β P.v P.κ₀ hm
  have hh (t : Point N → ℝ) :
      density h hu hw ρ P.m P.β P.v P.κ₀ t =
        angularScale P hN n * ∑ j : Fin n, (P.retune ρ).recorded hN (mesh n j) t := by
    rw [← P.scale_retune hN ρ n]
    exact (q.retuned ρ).exact_density hN hn hs t
  simp_rw [hh] at ht
  rw [← mul_sum] at ht
  rw [gridAvg,div_eq_div_iff (pow_pos hp _).ne' (q.angular_pos hN n).ne']
  linarith only [ht]

end Settings
end Tide
end Atlas
end Exciton
