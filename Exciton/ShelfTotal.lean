module

public import Exciton.ShelfCost

/-! Remove the constant error by averaging shifts, keeping a bound uniform on the complex source disk. -/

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

open Rime Census
variable {ρ : Axis d → ℝ} {t v a : Point N → ℝ} {i j : Point N} {k n : ℕ}

theorem comparison (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
    (hn : ∀ b, 6*k+13 ≤ N b) (t : Point N → ℝ) :
    |P.logError hN ψ z t| ≤ 8*(Fintype.card (Point N):ℝ)^2*fade k := by
  let M : ℝ := Fintype.card (Point N)
  have hm : 1 ≤ M := by unfold M; exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos (α:=Point N))
  let T (i : Point N) := localTilt (side s r) P.ρ i
  let G := (P.retune 0).logRest hN ψ z
  have hc : ∀ v t, |P.logError hN ψ z v-P.logError hN ψ z t| ≤ M*(fade k+M*(3*fade k)) :=
    all_sites (D:=P.logError hN ψ z) (fun _ _ _ ht => q.change_error hN hp hz hn ht)
  have hd : M*(fade k+M*(3*fade k))+M*(4*fade k) ≤ 8*M^2*fade k := by
    nlinarith only [mul_le_mul_of_nonneg_right (show M ≤ M^2 by nlinarith) (fade_nonneg k)]
  refine le_trans (small_difference (G:=G) (s:=fun i => Rime.twice (T i))
    ((q.retuned 0).rest_bound hN hp hz) ?_ hc t) hd
  intro v y hy
  refine approach_sum (q.adjusted_limit hN hp hz v) (fun i => ?_) y hy
  have hg : Rime.chart (side s r) P.ρ (T i) (inside i (3*k+4)) :=
    angle_step (fun b => by have := hn b; omega) i
  filter_upwards [q.cost_shift hN hp hz hg v] with m hm
  unfold G
  rwa [sub_sub_sub_cancel_right]

end Settings
end Tide
end Atlas
end Exciton
