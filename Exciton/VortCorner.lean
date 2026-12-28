module

public import Exciton.VortSmooth

/-! Two successive directional limits recover the Hessian from rectangle bounds. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze Filter Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {D : ℝ}

def corner {G : Type} [Add G] (f : G → ℝ) (x a b : G) :=
  f (x+a+b) - f (x+a) - (f (x+b)-f x)

theorem slope_major {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0)
    (hb : ∀ t : ℝ, |f t-f 0| ≤ |t| * D) : |a| ≤ D := by
  refine le_of_tendsto h.tendsto_slope_zero.abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [zero_add,smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr ht')]
  exact hb _

theorem corner_slope (hf : ContDiff ℝ 2 f) (x a b : E)
    (h : ∀ t : ℝ, |corner f x a (t • b)| ≤ |t| * D) :
    |dot b (raised f (x+a)) - dot b (raised f x)| ≤ D := by
  have hd := (smooth_value hf (x+a) b 0).sub (smooth_value hf x b 0)
  simp only [zero_smul,add_zero] at hd
  refine slope_major hd fun t => ?_
  have he := h t
  rw [corner,show f (x+a+t • b)-f (x+a)-(f (x+t • b)-f x) =
    f (x+a+t • b)-f (x+t • b)-(f (x+a)-f x) by ring] at he
  simpa only [Pi.sub_apply,zero_smul,add_zero] using he

theorem corner_curvature (hf : ContDiff ℝ 2 f) (x a b : E)
    (h : ∀ s t : ℝ, |corner f x (s • a) (t • b)| ≤ |t| * (|s| * D)) :
    |dot b (curvature f x a)| ≤ D := by
  have hd : HasDerivAt (fun s : ℝ => dot b (raised f (x+s • a)))
      (dot b (curvature f (x+(0:ℝ) • a) a)) 0 :=
    (dot b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (smooth_slope hf x a 0)
  simp only [zero_smul,add_zero] at hd
  refine slope_major hd fun s => ?_
  simpa only [zero_smul,add_zero] using corner_slope hf x (s • a) b (h s)

end Exciton.Boreas.Vortex
