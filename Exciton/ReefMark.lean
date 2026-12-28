module

public import Exciton.ReefCost

/-! Approximation of a normalized charged integral at the same shift as the uncharged one. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem Shape.share_mark (hf : Shape f M δ R) (h₀ : 0 < f 0)
    (hg : Close f g M δ R) (hc : Differentiable ℂ g)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) (hx : |x| ≤ 1/4) :
    share f M R (height f x)*‖arc g (Real.pi*R) 0/arc f (Real.pi*R) 0 - g x/f x‖ ≤
      984*δ/Real.sqrt M := by
  have hd := hf.accuracy
  have hm := hf.positive
  have he : ‖((x-hf.center:ℝ):ℂ)‖ = |x-hf.center| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
  have ht := hf.ratio_lip hg hc hf.central (by rw [he]; linarith [abs_sub x hf.center,hf.central])
  rw [he,show (hf.center:ℂ)+↑(x-hf.center) = x by simp,norm_sub_rev] at ht
  have hs := share_nonneg hf (height f x)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hf.estimate_arc hg hc hn) ht)) hs).trans ?_
  rw [mul_add,mul_left_comm (share ..) (2*δ)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hf.share_cap h₀ hn hx) (by positivity))
    (mul_le_mul_of_nonneg_left (hf.share_far h₀ hn hx) (by positivity))).trans_eq ?_
  ring

end Exciton.Glide
