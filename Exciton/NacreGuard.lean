module

public import Exciton.NacreCost
public import Exciton.NacreBell

/-! Stability of the two noncentral contour estimates under linear combinations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def remainder (g h : ℂ → ℂ) (w : ℂ) := fun z => g z - w*h z

structure Guard (f g : ℂ → ℂ) (M R c : ℝ) : Prop where
  nonneg : 0 ≤ c
  smooth : Differentiable ℂ g
  outer : ∀ x y : ℝ, |x| ≤ 1/4 → 1 ≤ |y| → |y| ≤ Real.pi*R →
    ‖g (x+y*Complex.I)/f x‖ ≤ c*Real.exp (-M/12)
  margin : ∀ x : ℝ, |x| ≤ 1/4 →
    ‖(arc g (Real.pi*R) x - arc g (Real.pi*R) 0)/f x‖ ≤ c*Real.exp (-M/12)

theorem Shape.guard (hf : Shape f M δ R) (hg : Close f g M δ R)
    (hc : Differentiable ℂ g) : Guard f g M R 1 := by
  have hp := hf.positive
  have hh (x : ℝ) (hx : |x| ≤ 1/4) (z : ℂ) (hz : ‖z‖ ≤ Real.exp (-M/10)) :
      ‖z/f x‖ ≤ 1*Real.exp (-M/12) := by
    rw [norm_div,one_mul]
    refine (div_le_div_of_nonneg_right hz (norm_nonneg _)).trans
      ((div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _)
        (hf.floor_simple hx)).trans ?_)
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [hf.small]
  refine ⟨zero_le_one,hc,fun x y hx hy ht => hh x hx _ ?_,
    fun x hx => hh x hx _ (hf.shift_small hg hc hx)⟩
  exact hg.far _ (by simpa using hx) (by simpa using hy) (by simpa using ht)

theorem arc_remainder (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (w : ℂ) (b x : ℝ) :
    arc (remainder g h w) b x = arc g b x - w*arc h b x := by
  have ha := hg.continuous
  have hb := hh.continuous
  unfold remainder
  rw [arc,intervalIntegral.integral_sub
    ((show Continuous (fun y : ℝ => g (x+y*Complex.I)) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun y : ℝ => w*h (x+y*Complex.I)) by fun_prop).intervalIntegrable ..),
    intervalIntegral.integral_const_mul]
  rfl

theorem Guard.sub (hg : Guard f g M R a) (hh : Guard f h M R b) (hw : ‖w‖ ≤ 2) :
    Guard f (remainder g h w) M R (a+2*b) := by
  have hc := hh.nonneg
  have hv (p q : ℂ) (x : ℝ) (hp : ‖p/f x‖ ≤ a*Real.exp (-M/12))
      (hq : ‖q/f x‖ ≤ b*Real.exp (-M/12)) :
      ‖(p-w*q)/f x‖ ≤ (a+2*b)*Real.exp (-M/12) := by
    rw [sub_div,mul_div_assoc]
    apply (norm_sub_le ..).trans
    rw [norm_mul,add_mul,mul_assoc]
    exact add_le_add hp (mul_le_mul hw hq (norm_nonneg _) zero_le_two)
  refine ⟨add_nonneg hg.nonneg (by positivity),hg.smooth.sub (hh.smooth.const_mul _),
    fun x y hx hy ht => hv _ _ x (hg.outer x y hx hy ht) (hh.outer x y hx hy ht),?_⟩
  intro x hx
  rw [arc_remainder hg.smooth hh.smooth,arc_remainder hg.smooth hh.smooth,sub_sub_sub_comm,
    ← mul_sub]
  exact hv _ _ x (hg.margin _ hx) (hh.margin _ hx)


end Glide

end Exciton
