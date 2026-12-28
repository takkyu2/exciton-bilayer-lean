module

public import Exciton.NacreGuard

/-! A centered combination cancels the two terms linear in the insertion responses. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def twice (f g h j : ℂ → ℂ) (p q : ℂ) :=
  remainder (remainder j h p) (remainder g f p) q

theorem twice_arc (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hj : Differentiable ℂ j) (p q : ℂ) (b : ℝ) :
    arc (twice f g h j p q) b 0 =
    (arc j b 0 - p*arc h b 0) - q*(arc g b 0 - p*arc f b 0) := by
  rw [twice,arc_remainder (g:=remainder j h p) (h:=remainder g f p)
    (hj.sub (hh.const_mul p)) (hg.sub (hf.const_mul p)),
    arc_remainder hj hh,arc_remainder hg hf]

theorem twice_id (f g h j : ℂ → ℂ) (p q z : ℂ) :
    twice f g h j p q z / f z =
      (j z/f z-(g z/f z)*(h z/f z)) + (g z/f z-p)*(h z/f z-q)
       + (p*q)*(f z/f z-1) := by
  unfold twice remainder
  simp only [div_eq_mul_inv]
  ring

theorem twice_norm {p q : ℂ} (hf : f z ≠ 0)
    (hj : ‖j z/f z-(g z/f z)*(h z/f z)‖ ≤ ε)
    (hg : ‖g z/f z-p‖ ≤ a) (hh : ‖h z/f z-q‖ ≤ a) :
    ‖twice f g h j p q z/f z‖ ≤ ε + a^2 := by
  rw [twice_id,div_self hf,sub_self,mul_zero,add_zero]
  exact (norm_add_le ..).trans (add_le_add hj
    (by rw [norm_mul,sq]; exact mul_le_mul hg hh (norm_nonneg _) ((norm_nonneg _).trans hg)))

theorem twice_guard (hf : Shape f M δ R) (hg : Close f g M δ R) (hh : Close f h M δ R)
    (hj : Close f j M δ R) (dg : Differentiable ℂ g) (dh : Differentiable ℂ h)
    (dj : Differentiable ℂ j) :
    Guard f (twice f g h j (g hf.center/f hf.center) (h hf.center/f hf.center)) M R 9 := by
  have hp := hf.norm_center hg hf.central
  have hq := hf.norm_center hh hf.central
  have ht := ((hf.guard hj dj).sub (hf.guard hh dh) hp).sub
    ((hf.guard hg dg).sub (hf.guard hf.self hf.smooth) hp) hq
  norm_num at ht
  exact ht


end Glide

end Exciton
