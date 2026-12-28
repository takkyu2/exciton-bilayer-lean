module

public import Exciton.FlintCorner

/-! Bound the covariance of two observations by the initial graph condition. -/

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

theorem Ready.corner (hl : Ready l K H) (j : Jet f g H (2*K)) (hg : Quiet g)
    (hr : Traced r b) (hh : Traced h b') (hk : Quiet k) (hs : Safe W 0 l d)
    (hb : Cornered W (0+cov l) d c H b b' (fun z => k z + r z*h z)) (x : E) :
    0 ≤ d^2*c^2 + (examine l f k x + examine l f r x * examine l f h x) := by
  induction l generalizing f g H r b h b' k with
  | nil =>
    have ht := hb x 0
    simp only [margin,cov,zero_add,LinearMap.zero_apply,add_zero,map_zero,norm_zero,
      zero_pow (by decide : 2 ≠ 0),joined,dot_swap (0:E)] at ht
    simp only [examine]
    linarith only [ht,sq_nonneg (‖W (augment H b x 0)‖)]
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := hl.head j
    apply ih h₁ h₂ (hm.force_quiet hg) (hm.traced hg hr) (hm.traced hg hh) (hm.quiet hk)
      hs.tail
    have h₃ := hm.corner hg hr hh (hk.plus (hr.val.prod hh.val)) hs.start hs.tail.self
      (by simpa only [cov,add_assoc] using hb) (c:=c)
    have he : adjust f a r h (fun z => k z+r z*h z) =
        fun z => watch f a k z + watch f a r z*watch f a h z := by
      funext z
      simp only [adjust,add_sub_cancel_right]
    rwa [he] at h₃

end Exciton.Glaze
