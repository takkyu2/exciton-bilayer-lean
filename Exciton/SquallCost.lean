module

public import Exciton.HailTaylor

/-! Displacement at nonzero background and the remaining Gaussian upper envelope. -/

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


theorem Jet.quad (j : Jet f g H D) (x y : E) :
    |totalCost f (x+y)-totalCost f x-rate g x y-‖y‖^2/2| ≤ D * ‖y‖^2 := by
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope
    (fun r : ℝ => f (x+r • y)) (fun r => dot y (g (x+r • y))) zero_lt_one
    (j.val_cont x y).continuousOn (fun r _ => j.value _ _ r)
  simp only [one_smul,zero_smul,add_zero,sub_zero,div_one] at hh
  have hn : ‖g (x+t • y) - g x‖ ≤ D * ‖y‖ := by
    have h := j.lip x y t
    rw [abs_of_pos ht.1] at h
    exact h.trans (mul_le_of_le_one_right (mul_nonneg j.nn (norm_nonneg y)) ht.2.le)
  have he : totalCost f (x+y)-totalCost f x-rate g x y-‖y‖^2/2 =
      dot y (g (x+t • y)-g x) := by
    rw [totalCost,totalCost,rate,map_add,map_sub,hh,norm_add_sq_real,dot_swap y x,
      show dot x y = inner ℝ x y by rfl]
    ring
  rw [he]
  exact (dot_abs ..).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans
    (le_of_eq (by ring)))

theorem Jet.increment (j : Jet f g H D) (hd : D ≤ 1/16) (x y : E) :
    shell f (x+y) ≤ shell f x * Real.exp (-(‖y‖^2)/4) * Real.exp (-rate g x y) := by
  rw [shell_cost,shell_cost,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [(abs_le.mp (j.quad x y)).1,
    mul_le_mul_of_nonneg_right hd (sq_nonneg ‖y‖),sq_nonneg ‖y‖]

theorem Jet.envelope (j : Jet f g H D) (hd : D ≤ 1/16) (he : dot x (g 0) = 0) :
    shell f x ≤ shell f 0 * Real.exp (-(3/8)*‖x‖^2) := by
  rw [shell_cost,shell_cost,← Real.exp_add,Real.exp_le_exp]
  linarith only [(abs_le.mp (j.cost x he)).1,mul_le_mul_of_nonneg_right hd (sq_nonneg ‖x‖),
    sq_nonneg ‖x‖]


end Exciton.Glaze
