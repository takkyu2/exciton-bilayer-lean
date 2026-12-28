module

public import Exciton.ThawBranch
public import Exciton.DriftLow

/-! Pinned-angle limits of the compact comparison terms at arbitrary twist. -/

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

open Boreas.Vortex.Drift Real
variable {G : ℂ → (Point N → ℝ) → ℝ} {c D : ℝ} {K₀ : Edge N → Edge N → ℝ}
    {J : Axis d → ℝ} {L : Axis d → ℕ}

theorem chart_invariant (hc : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (J ρ : Axis d → ℝ) (L : Axis d → ℕ) : Invariant (chartWeight L J ρ b.low) := by
  intro θ a k
  have he : angleBond L ρ (fun i => θ i + a - k i*(2*π)) =
      fun e => angleBond L ρ θ e - ((k e.1 - k (tip e):ℤ):ℝ)*(2*π) := by
    funext e
    simp only [angleBond,Int.cast_sub]; ring
  rw [chartWeight,chartWeight,he,all_turns (low_turn b hc.shift) (angleBond L ρ θ)
    (fun e => k e.1-k (tip e))]
  have hh (x y c : ℝ) (m n : ℤ) :
      Real.cos ((x+a-m*(2*π))-(y+a-n*(2*π))-c) = Real.cos (x-y-c) := by
    rw [show x+a-m*(2*π)-(y+a-n*(2*π))-c = x-y-c+((n-m:ℤ):ℝ)*(2*π) by
      rw [Int.cast_sub]; ring,cos_add_int_mul_two_pi]
  simp only [spinCost,hh]

theorem chart_angles (w : CoolingData J) (L : Axis d → ℕ) (ρ : Axis d → ℝ)
    (B : (Edge N → ℝ) → ℝ) (t : Pinned N ℝ) :
    angleFactor w.arcs (fun y => -B (inRadians w.arcs y)) (angleMap w.arcs (loadTwist w.arcs L ρ) t) =
      chartWeight L J ρ B (unitAngle t) := by
  have hh := bond_map w.arcs L ρ t
  rw [angleFactor,hh,sub_neg_eq_add,chartWeight]
  congr 3
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  have he := congrFun hh (x,i)
  rw [inRadians,angleBond] at he
  simp only [Solis.cost,Solis.density,Arc.scale_sq (w.root i)]
  rw [← he,Real.cos_neg]

theorem chart_limit (w : CoolingData J) (hc : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (L : Axis d → ℕ) (ρ : Axis d → ℝ) :
    Tendsto (fun m => gridAvg m (chartWeight L J ρ b.low)) atTop
      (𝓝 (compactZ L J ρ (-b.low))) := by
  have he : compactZ L J ρ (-b.low) = pinnedAvg (chartWeight L J ρ b.low) := by
    simp only [compactZ,pinnedAvg,chartWeight,Pi.neg_apply,sub_neg_eq_add]
  rw [he]
  apply grid_limit (chart_invariant hc b J ρ L)
  simp_rw [← chart_angles w L ρ]
  exact (factor_cont _ (low_cont hc b w.room)).comp (angle_cont _ _)
end Tide
end Atlas
end Exciton
