module

public import Exciton.MeltMean
public import Exciton.MeltDisk
public import Exciton.Stiffness

/-! Convert a finite difference to the physical canonical curvature on a general finite hopping graph. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter Topology
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E} {m : ℕ}
    {U β b C d t s u v r : ℝ} {z : ℂ} {A B : E → ℝ}

theorem drop_curvature (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ)
    (hβ : 0 < β) (hb : 0 ≤ b) (hc : ∀ i, |g.amp i| ≤ b)
    (ha : ∀ i, |A i| ≤ 1) (hd : ∀ i, |B i| ≤ 1)
    (he : extensive g β b ≤ C) (hv : 0 < v) (ht : 0 < t) (hr : t < 1/C)
    (hs : 12*C^3*t ≤ v)
    (h : Z g m U β (t • A) (t • B)+Z g m U β ((-t) • A) ((-t) • B) ≤
      (2-4*v*t^2)*Z g m U β 0 0) :
    v/β ≤ curvature g m U β A B := by
  let F (x : ℝ) := Z g m U β (x • A) (x • B)
  have h₀ : F 0 = Z g m U β 0 0 := by simp [F]
  have hp := (zero_lt_one.trans_le ((extensive_ge g β hb).trans he))
  have hz : 0 < F 0 := Z_pos g hm _ _ _ _
  have hs' := drop_derivative (f:=F) (j:=currentSum g m U β A B)
    (currentSum_real hg _ _ _ _ _) (currentSum_diff g m U β A B) (currentSum_origin hg _ _ _ _ _)
    hz (by simp only [F,neg_smul,Z_even hg]) hp hv ht hr
    (fun _ hw => by rw [h₀]; exact current_local hg hm U hb hc ha hd he hw) hs
    (by rw [h₀]; exact h)
  rw [h₀] at hs'
  rw [curvature_eq hg hm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (Z_pos g hm ..)).mpr hs') hβ.le

end Exciton.Weak
