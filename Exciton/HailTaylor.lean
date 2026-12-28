module

public import Exciton.HailEven

/-! Bounds on log mass, tilt and curvature on any remaining allowed direction. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}


def totalCost (f : E → ℝ) (x : E) := ‖x‖^2/2 + f x
def rate (g : E → E) (x y : E) := dot y (x+g x)
def bending (H : E → E →ₗ[ℝ] E) (x y : E) := dot y (y+H x y)

omit [InnerProductSpace ℝ E] in
theorem shell_cost (f : E → ℝ) (x : E) : shell f x = Real.exp (-totalCost f x) := by
  rw [shell,totalCost]
  congr 1
  ring

theorem Jet.total_deriv (j : Jet f g H D) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => totalCost f (x+s • y)) (rate g (x+t • y) y) t := by
  have h₁ : HasDerivAt (fun s : ℝ => ‖x+s • y‖^2/2) (dot y (x+t • y)) t := by
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
      map_add,map_smul,smul_eq_mul,dot_self,dot_swap y x]
    rw [show dot x y = inner ℝ x y by rfl]
    convert (((hasDerivAt_const t (‖x‖^2)).fun_add
      (((hasDerivAt_id' t).mul_const (inner ℝ x y)).const_mul 2)).fun_add
       (((hasDerivAt_id' t).pow 2).mul_const (‖y‖^2))).div_const 2 using 1
    ring
  rw [rate,map_add]
  exact h₁.fun_add (j.value x y t)

theorem Jet.rate_deriv [FiniteDimensional ℝ E] (j : Jet f g H D) (x y : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => rate g (x+s • y) y) (bending H (x+t • y) y) t := by
  have ht : HasDerivAt (fun s : ℝ => x+s • y) y t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
  exact (dot y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (ht.fun_add (j.slope x y t))

theorem Jet.bends (j : Jet f g H D) (x y : E) :
    |bending H x y - ‖y‖^2| ≤ D*‖y‖^2 := by
  rw [bending,map_add,dot_self,add_sub_cancel_left]
  refine (dot_abs ..).trans ((mul_le_mul_of_nonneg_left (j.bound x y) (norm_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

theorem Jet.tilt (j : Jet f g H D) (x y : E) (he : dot y (g 0) = 0) :
    |rate g x y| ≤ (1+D)*‖y‖*‖x‖ := by
  have ht : ‖g x - g 0‖ ≤ D * ‖x‖ := by simpa using j.lip 0 x 1
  rw [rate,show dot y (x+g x) = dot y (x+(g x-g 0)) by rw [map_add,map_add,map_sub,he,sub_zero]]
  refine (dot_abs ..).trans ((mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add_right ht _)) (norm_nonneg _)).trans ?_)
  exact le_of_eq (by ring)

theorem Jet.cost (j : Jet f g H D) (x : E) (he : dot x (g 0) = 0) :
    |totalCost f x - totalCost f 0 - ‖x‖^2/2| ≤ D * ‖x‖^2 := by
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope
    (fun r : ℝ => f (0+r • x)) (fun r => dot x (g (0+r • x))) zero_lt_one
    (j.val_cont 0 x).continuousOn (fun r _ => j.value _ _ r)
  simp only [zero_add,one_smul,zero_smul,sub_zero,div_one] at hh
  have hn : ‖g (t • x) - g 0‖ ≤ D * ‖x‖ := by
    have h := j.lip 0 x t
    rw [zero_add,abs_of_pos ht.1] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg j.nn (norm_nonneg x)) ht.2.le)
  rw [totalCost,totalCost,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,zero_add,
    add_sub_assoc,add_sub_cancel_left,← hh,← sub_zero (dot x _),← he,← map_sub]
  exact (dot_abs ..).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
    (le_of_eq (by ring)))


end Exciton.Glaze
