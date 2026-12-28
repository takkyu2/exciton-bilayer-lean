module

public import Exciton.BathTest

/-! Exact realization of directional and rectangular increments by a Hessian value. -/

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


theorem line_mean {r s : ℝ → ℝ} (h : ∀ t, HasDerivAt r (s t) t) :
    ∃ t, r 1 - r 0 = s t := by
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope r s zero_lt_one
    (continuous_iff_continuousAt.mpr fun t => (h t).continuousAt).continuousOn
    (fun t _ => h t)
  exact ⟨t,by simpa using ht.symm⟩

theorem Jet.incr (j : Jet f g H D) (x a w : E) :
    ∃ y, f (x+a+w) - f (x+w) - (f (x+a) - f x) = dot a (g (y+w) - g y) := by
  obtain ⟨t,ht⟩ := line_mean
    (fun t => (j.value (x+w) a t).fun_sub (j.value x a t))
  refine ⟨x+t • a,?_⟩
  simp only [zero_smul,add_zero,one_smul] at ht
  rw [map_sub,show x+t • a + w = x+w+t • a by abel]
  rw [show x+a+w = x+w+a by abel]
  linarith only [ht]

variable [FiniteDimensional ℝ E]

theorem Jet.grad_diff (j : Jet f g H D) (x a w : E) :
    ∃ y, dot a (g (x+w) - g x) = dot a (H y w) := by
  have hd (t : ℝ) : HasDerivAt (fun r : ℝ => dot a (g (x+r • w)))
      (dot a (H (x+t • w) w)) t :=
    (dot a).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (j.slope _ _ _)
  obtain ⟨t,ht⟩ := line_mean hd
  exact ⟨x+t • w,by simpa only [one_smul,zero_smul,add_zero,map_sub] using ht⟩

theorem Jet.rectangle (j : Jet f g H D) (x a w : E) :
    ∃ y, f (x+a+w) - f (x+w) - (f (x+a) - f x) = dot a (H y w) := by
  obtain ⟨z,hz⟩ := j.incr x a w
  rw [hz]
  exact j.grad_diff z a w

theorem Jet.shift_diff (j : Jet f g H D) (hl : Mirror L) (x y a w : E) :
    ∃ z, dot y (shiftG L g (a+w) x) - dot y (shiftG L g a x) =
      dot (L y) (w + H z w) := by
  obtain ⟨z,hz⟩ := j.grad_diff (L x+a) (L y) w
  refine ⟨z,?_⟩
  rw [shiftG,shiftG,hl.symm,hl.symm,← add_assoc (L x) a w]
  simp only [map_add,map_sub] at hz ⊢
  linarith only [hz]


end Exciton.Glaze
