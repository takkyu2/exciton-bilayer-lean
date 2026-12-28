module

public import Exciton.GraphCooling

/-! Cooling and physical order on the rectangular grid. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {w : Edge S → ℝ} {r : ι → ℝ} {U β : ℝ} {m : ℕ}
open Cold Filter Topology

theorem torus_limit (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e)
    (hm : m ≤ Fintype.card (Point S)) (hu : 0 < U) (r s : ι → ℝ) :
    regularTwist w m U r s ∧ Tendsto (fun β => stiffness w m U β r s) atTop
      (𝓝 (groundStiffness w m U r s)) := by
  have h : Magnet.Connected (grid w) U :=
    ⟨proper hS w,hw,fun x y => ⟨_,Spread.shortest w x y⟩,hu⟩
  obtain ⟨h₁,h₂,h₃⟩ := finite_limit h hm (seam S (angle S r)) (seam S (angle S s))
  exact ⟨⟨h₁,h₂⟩,h₃.div_const _⟩

theorem energy_order (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e)
    (hm : m ≤ Fintype.card (Point S)) (hu : 0 < U) (r : ι → ℝ) :
    groundStiffness w m U r r ≤ groundStiffness w m U r (-r) := by
  have he : angle S (-r) = -angle S r := by ext; simp [angle]
  apply le_of_tendsto_of_tendsto (torus_limit hS hw hm hu r r).2 (torus_limit hS hw hm hu r (-r)).2
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  rw [stiffness,stiffness,he,seam_neg]
  exact div_le_div_of_nonneg_right (curvature_le (proper hS w) hm hu.le hb _) (by positivity)

end EdgeLimit

end Exciton
