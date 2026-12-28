module

public import Exciton.ThawUnit
public import Exciton.VaultScale

/-! A dimension-independent quadratic estimate for the local correction in the direction of a uniform twist. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Torus.Trails Knots Glide
variable {P : ι → ℕ} {ρ K : ι → ℝ} {ξ μ γ : ℝ} {θ : Point N → ℝ}
    {A : Edge N → ℝ} {W : (Edge N → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem rate_tiny (hd : Fintype.card ι ≤ 3) (hq : γ ≤ 1/10^94) :
    Trails.rate ι (81920*γ) ≤ 1/10^25 := by
  have hv := volume_nn ι
  have hn : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hd
  unfold Trails.rate
  have hp : 16*(81920*γ) ≤ 16*(81920*(1/10^94)) := by linarith
  refine (mul_le_mul (mul_le_mul hp
    (pow_le_pow_left₀ hv (dim_cost hd) 4) (by positivity) (by positivity)) hn
    (by positivity) (by positivity)).trans (by norm_num)

theorem CoolingData.edge_bend (D : CoolingData K) (hd : Fintype.card ι ≤ 3)
    (ht : torque N P K ρ = (1/4:ℝ)^2) (hg : 0 < γ) (hq : γ ≤ 1/10^94)
    (hW : FlatBound W (Trails.toll (81920*γ))) (θ : Point N → ℝ) (μ ξ : ℝ) :
    |W (angleBond P ((μ+ξ) • ρ) θ) + W (angleBond P ((μ-ξ) • ρ) θ) -
        2*W (angleBond P (μ • ρ) θ)| ≤ ξ^2/10^25 := by
  rw [(angle_push P ρ θ ξ μ).1,(angle_push P ρ θ ξ μ).2]
  refine (Trails.energy (by positivity : 0 ≤ 81920*γ) hW _ _).trans ?_
  exact (mul_le_mul (rate_tiny hd hq) (D.push_le ht ξ)
    (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num)).trans_eq (by ring)

end Exciton.Boreas.Vortex
