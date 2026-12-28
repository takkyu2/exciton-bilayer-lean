module

public import Exciton.FlintStart

/-! Dimension free mixed covariance bound for an orthogonal frame. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {k : E → ℝ} {b' : E → E}

variable [FiniteDimensional ℝ E]

theorem Tray.corner_cost (e : Tray l f g H D) (hs : Safe W 0 l (1/16))
    (hc : 0 ≤ c) (he : ∀ x y, ‖W (H x y)‖ ≤ 1/12000*‖W y‖)
    (hr : Traced r b) (hb : ∀ x, ‖W (b x)‖ ≤ 1/12000*c)
    (hh : Traced h b') (ht : ∀ x y, |dot y (b' x)| ≤ c/12000*‖W y‖) (x : E) :
    examine l f (fun z => r z*h z) x - examine l f r x*examine l f h x ≤ (1/16:ℝ)^2*c^2 := by
  let k := fun z => -(r z*h z)
  have hk : Quiet k := by simpa only [zero_sub] using (Quiet.fixed 0).minus (hr.val.prod hh.val)
  have h₁ : Cornered W (0+cov l) (1/16) c H b b' (fun z => k z+r z*h z) := by
    simpa only [k,neg_add_cancel] using start_corner hs.self hc he hb ht
  have hv := (e.frame.ready e.jet e.small).corner
    (e.jet.enlarge (by linarith only [e.jet.nn])) e.grad hr hh hk hs h₁ x
  have hz : examine l f k x = -examine l f (fun z => r z*h z) x := by
    have hu := (e.mean x).scale (-1) (hr.val.prod hh.val)
    simpa only [k,survey,neg_one_mul] using hu
  rw [hz] at hv
  linarith only [hv]

end Exciton.Glaze
