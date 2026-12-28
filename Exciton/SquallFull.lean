module

public import Exciton.SquallMoment

/-! A centered stiffness estimate for all windings and at most three residual labels. -/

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

variable {I J : Type} [Fintype I] [Fintype J] {o : I}
    {r : I × (J → ℤ) → E} {b : I → ℝ} {θ : I → J → ℝ} {c₀ : I → J → ℤ}


theorem Jet.offset (j : Jet f g H D) (hd : D ≤ 1/16) (hx : dot x (g 0) = 0) (y : E) :
    shell f (x+y) ≤
      (shell f 0 * Real.exp (‖y‖^2/4-dot y (g 0))) * Real.exp (-(‖x‖^2)/8) := by
  have ht := j.increment hd 0 (x+y)
  rw [zero_add,rate,zero_add,dot_left,hx,zero_add] at ht
  have hn : ‖x‖ ≤ ‖x+y‖ + ‖y‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (x+y) y
  refine ht.trans ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (shell_pos ..).le
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hn 2,sq_nonneg (‖x+y‖-‖y‖)]

def wound (r : I × (J → ℤ) → E) (b : I → ℝ) (f : E → ℝ) (y : E) :=
  ∑' z, Real.exp (b z.1) * shell f (r z + y)

theorem Gap.mass (h : Gap o r b θ) (j : Jet f g H D) (hd : D ≤ 1/16)
    (he : ∀ z, dot (r z) (g 0) = 0) :
    BranchMass f r (fun z => Real.exp (b z.1)) (wound r b f) := by
  intro y
  obtain ⟨c,hc⟩ := h.far
  let A := shell f 0 * Real.exp (‖y‖^2/4-dot y (g 0))
  have ha : 0 ≤ A := mul_nonneg (shell_pos ..).le (Real.exp_pos _).le
  let F := fun z => Real.exp (b z.1) * shell f (r z + y)
  have ht (z : I × (J → ℤ)) : F z ≤ A * decay (z.2 - c z.1) := by
    refine (mul_le_mul_of_nonneg_left (j.offset hd (he z) y) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (exp_decay _)) ha
    rw [Real.exp_le_exp]
    linarith only [h.weak hc z]
  obtain ⟨_,hs,_⟩ := has_decay c ha
    (fun z => show 0 ≤ F z from mul_nonneg (Real.exp_pos _).le (shell_pos ..).le) ht
  exact hs.summable.hasSum

theorem Gap.loss (h : Gap o r b θ) (j : Jet f g H D) (hd : D ≤ 1/16)
    (he : ∀ z, dot (r z) (g 0) = 0) (hi : Fintype.card I ≤ 3) (hj : Fintype.card J ≤ 3)
    (hy : dot y (g 0) = 0) (hs : ‖y‖ ≤ 1/4) :
    wound r b f y + wound r b f (-y) ≤ (2-‖y‖^2/8) * wound r b f 0 := by
  obtain ⟨m,hm,hm'⟩ := h.moment hi hj
  have ht := h.mass j hd he
  have hb (z : I × (J → ℤ)) : 0 ≤ Real.exp (b z.1) := (Real.exp_pos _).le
  have hz := ht.base hb (o,0) h.zero (by rw [h.init,Real.exp_zero])
  exact j.dip hd ht hb he hm hm' hz hy hs


end Exciton.Glaze
