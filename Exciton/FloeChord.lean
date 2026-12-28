module

public import Exciton.FloeDip
public import Exciton.Vault

/-! A strict midpoint inequality bounds the adjacent secants on the entire source interval. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

def Bowl (H : ℝ → ℝ) (M : ℝ) : Prop :=
  ContinuousOn H Knots.zone ∧ ∀ x t : ℝ, |x| ≤ 1/4 → |t| ≤ 1 →
    M/4*t^2 ≤ H (x+t) + H (x-t) - 2*H x

theorem Bowl.chord (h : Bowl H M) (hm : 0 < M) (hx : |x| ≤ 1/4) (hz : |z| ≤ 1/4)
    (hy : x < y) (hy' : y < z) :
    (H y-H x)*(z-y) ≤ (H z-H y)*(y-x) := by
  let f := fun w : ℝ => H w * (z-x) - w * (H z-H x)
  have hsub : Set.Icc x z ⊆ Knots.zone :=
    Set.Icc_subset_Icc (abs_le.mp hx).1 (abs_le.mp hz).2
  have hc : ContinuousOn f (Set.Icc x z) :=
    ((h.1.mono hsub).mul continuousOn_const).sub (continuousOn_id.mul continuousOn_const)
  obtain ⟨w,hw,hg⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (hy.trans hy').le) hc
  have hu := hg (show y ∈ Set.Icc x z from ⟨hy.le,hy'.le⟩)
  change f y ≤ f w at hu
  unfold f at hu
  rcases hw.1.eq_or_lt with hw'|hw'
  · subst w; linarith only [hu]
  rcases hw.2.eq_or_lt with hw''|hw''
  · subst w; linarith only [hu]
  let t := min (w-x) (z-w)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have h₁ : t ≤ w-x := min_le_left _ _
  have h₂ : t ≤ z-w := min_le_right _ _
  have h₃ : f (w+t) ≤ f w := hg (show w+t ∈ Set.Icc x z from ⟨by linarith,by linarith⟩)
  have h₄ : f (w-t) ≤ f w := hg (show w-t ∈ Set.Icc x z from ⟨by linarith,by linarith⟩)
  have h₅ := h.2 w t (Knots.in_zone.mp (hsub hw))
    (by rw [abs_of_pos ht]; linarith [(abs_le.mp hx).1,(abs_le.mp hz).2])
  have h₆ := mul_pos (lt_of_lt_of_le (by positivity : 0 < M/4*t^2) h₅)
    (sub_pos.mpr (hy.trans hy'))
  unfold f at h₃ h₄
  linarith only [h₃,h₄,h₆]

end Saddle

end Exciton.Boreas.Vortex
