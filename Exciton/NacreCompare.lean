module

public import Exciton.NacreArc

/-! Uniform nonvanishing under a local change and the ratio with that change present. -/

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

theorem near_one (hg : Close f g M δ R) (dg : Differentiable ℂ g)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0 - 1‖ ≤ 641*δ := by
  have hh := norm_sub_le_norm_sub_add_norm_sub (arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0)
    (g hf.center/f hf.center) 1
  have hs : 1 ≤ Real.sqrt M := (Real.one_le_sqrt.mpr (hf.room hn))
  have hc := hg.center hf.center (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith [hf.central])
  exact hh.trans ((add_le_add (hf.estimate_arc hg dg hn) hc).trans
    (by linarith [div_le_self (by linarith [hf.accuracy] : 0 ≤ 640*δ) hs]))

theorem half (hg : Close f g M δ R) (dg : Differentiable ℂ g)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    1/2 ≤ ‖arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0‖ := by
  have hh := norm_le_norm_sub_add 1 (arc g (Real.pi*R) 0 / arc f (Real.pi*R) 0)
  rw [norm_one,norm_sub_rev] at hh
  linarith [hf.near_one hg dg hn,hf.small]

theorem influence (hg : Close f g M δ R) (hh : Close f h M δ R)
    (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (he : 0 ≤ ε) (hv : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖j z/f z-(g z/f z)*(h z/f z)‖ ≤ ε)
    (hj : Close f j M δ R) (dj : Differentiable ℂ j)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    let b := Real.pi*R
    ‖arc j b 0 / arc g b 0 - arc h b 0 / arc f b 0‖ ≤ 32*ε+6402*δ/M := by
  let b := Real.pi*R
  have ha := hf.half hg dg hn
  have hne : arc g b 0 ≠ 0 := by
    intro hx
    change 1/2 ≤ ‖arc g b 0 / _‖ at ha
    rw [hx,zero_div,norm_zero] at ha
    norm_num at ha
  have ht := hf.covariance hg hh dg dh he hv hj dj hn
  have ha' := mul_le_mul_of_nonneg_right ha
    (norm_nonneg (arc j b 0 / arc g b 0 - arc h b 0 / arc f b 0))
  rw [← norm_mul,mul_sub,mul_comm _ (arc j b 0 / arc g b 0),div_mul_div_cancel₀ hne] at ha'
  dsimp only at ht ⊢
  unfold b at ha'
  simp only [div_eq_mul_inv] at ht ha' ⊢
  linarith
end Shape


end Glide

end Exciton
