module

public import Exciton.NacreSecond

/-! The charge integral transfers truncated products with only an inverse-volume remainder. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

variable (hg : Close f g M δ R) (hh : Close f h M δ R)
    (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (he : 0 ≤ ε) (hv : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖j z/f z-(g z/f z)*(h z/f z)‖ ≤ ε)

include hg hh dg dh he hv

theorem covariance (hj : Close f j M δ R) (dj : Differentiable ℂ j)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    let b := Real.pi*R
    ‖arc j b 0 / arc f b 0 - (arc g b 0 / arc f b 0)*(arc h b 0 / arc f b 0)‖ ≤
      16*ε+3201*δ/M := by
  let b := Real.pi*R
  let p := g hf.center/f hf.center
  let q := h hf.center/f hf.center
  let A := fun u : ℂ → ℂ => arc u b 0 / arc f b 0
  let D := twice f g h j p q
  have ht : ‖A D‖ ≤ 16*ε+3200*δ/M := hf.twice_integral hg hh dg dh he hv hj dj hn
  have ha : A j-A g*A h = A D-(A g-p)*(A h-q) := by
    unfold A D
    rw [twice_arc hf.smooth dg dh dj,sub_div,sub_div,mul_div_assoc,mul_div_assoc,sub_div,
      mul_div_cancel_right₀ _ (hf.arc_ne hn)]
    ring
  have hb : ‖(A g-p)*(A h-q)‖ ≤ δ/M := by
    rw [norm_mul]
    have hd := hf.accuracy
    have hp := hf.positive
    refine (mul_le_mul (hf.estimate_arc hg dg hn) (hf.estimate_arc hh dh hn)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [← sq,div_pow,Real.sq_sqrt hp.le]
    exact div_le_div_of_nonneg_right (by nlinarith [hf.small]) hp.le
  change ‖A j-A g*A h‖ ≤ _
  rw [ha]
  exact ((norm_sub_le ..).trans (add_le_add ht hb)).trans_eq (by ring)

end Shape


end Glide

end Exciton
