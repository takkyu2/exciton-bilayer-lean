module

public import Exciton.ColdPeriod
public import Exciton.GridCooling

/-! Strict ordering of the two ground-state stiffnesses in every direction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Torus Cold
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {w : Edge S → ℝ} {r : ι → ℝ} {U β : ℝ} {m : ℕ}

theorem strict_ground (hS : ∀ i, 3 ≤ S i) (hw : ∀ e, 0 < w e) (hm : 0 < m)
    (hv : m < Fintype.card (Point S)) (hu : 0 < U) (hr : r ≠ 0) :
    groundStiffness w m U r r < groundStiffness w m U r (-r) := by
  have h : Magnet.Connected (grid w) U :=
    ⟨proper hS w,hw,fun x y => ⟨_,Spread.shortest w x y⟩,hu⟩
  have ho : Ordinary (grid w) :=
    ⟨fun _ _ hd hs => separate hS hd hs,fun _ _ hs => no_reverse hS hs⟩
  have he : angle S (-r) = -angle S r := by ext; simp [angle]
  have hn : angle S r ≠ 0 := by
    intro hz
    apply hr
    funext i
    have h : (S i:ℝ) * r i = 0 := congrFun hz i
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (NeZero.ne (S i)))
  rw [groundStiffness,groundStiffness,he,seam_neg]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact (cold_criterion h ho hm hv _).mpr ((heat_criterion h ho hm hv zero_lt_one _).mp
    (strict_seam hS hw hm hv hu zero_lt_one hn))


end Winding

end Exciton
