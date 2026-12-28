module

public import Exciton.ShelfAngle

/-! Bond extensions agree on a ball whenever the restricted edge fields agree. -/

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

open Reservoir
namespace Rime

open Boreas.Vortex Knots Torus.Trails
variable {a : Point N → ℝ} {ρ : Axis d → ℝ} {P : Axis d → ℕ}
    {k m : ℕ} {i j x y : Point N} {t v : Point N → ℝ} {A C : Edge N → ℝ}

theorem chart_same (h : ∀ e : Edge N, Torus.distance i e.1 ≤ m+1 → A e = C e) :
    Trails.chart i m A = Trails.chart i m C := by
  have hz (J : Finset (Edge N)) :
      Trails.chart i m (∑ e ∈ J, Pi.single e (A e-C e)) = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      rw [sum_empty]
      exact add_left_cancel (by rw [← chart_add,zero_add,add_zero] : Trails.chart i m (0:Edge N → ℝ) +
        Trails.chart i m 0 = Trails.chart i m 0 + 0)
    | @insert e J he ih =>
      rw [sum_insert he,chart_add,ih,add_zero]
      funext j
      rcases chart_step i m e (A e-C e) j with hh|⟨_,hk,hh|hh⟩
      · exact hh
      · simpa only [h e hk,sub_self,Pi.zero_apply] using hh
      simpa only [h e hk,sub_self,neg_zero,Pi.zero_apply] using hh
  have he : (∑ e : Edge N, Pi.single e (A e-C e)) + C = A := by
    funext e
    simp [Pi.single_apply]
  rw [← he,chart_add,hz,zero_add]

theorem local_read (hg : chart P ρ a (inside i k)) (hm : m < k)
    {ε : ℝ} {W : (Point N → ℝ) → ℝ}
    (hw : SmallPiece Torus.distance i m ε W) (t : Point N → ℝ) :
    transfer W i m (angleBond P ρ t) = W (t+twice a) := by
  have hh := chart_same (i:=i) (m:=m) (A:=angleBond P ρ t) (C:=Trails.slope (t+twice a))
    (fun e he => hg.edge (mem_filter.mpr ⟨mem_univ _,he.trans hm⟩) t)
  exact (congrArg W hh).trans (transfer_slope hw _)

end Rime

end Atlas
end Exciton
