module

public import Exciton.RealModes

/-! Cauchy estimates on a smaller strip also control differences between two imaginary tilts. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

def wall (t : ℝ) := {z : ℂ | |z.re| ≤ t}

theorem wall_convex (t : ℝ) : Convex ℝ (wall t) := by
  have he : wall t = {w : ℂ | -t ≤ w.re} ∩ {w : ℂ | w.re ≤ t} := by
    ext w
    simp only [wall,Set.mem_ofPred_eq,Set.mem_inter_iff,abs_le]
  rw [he]
  exact (convex_halfSpace_ge Complex.reCLM.isLinear _).inter
    (convex_halfSpace_le Complex.reCLM.isLinear _)

theorem wall_room (hb : 2000 ≤ β) (hx : x ∈ wall (β/10)) :
    Metric.closedBall x 1 ⊆ wall (β/8) := by
  intro w hw
  rw [Metric.mem_closedBall,dist_eq_norm] at hw
  have he := (abs_re_le_norm _).trans hw
  rw [Complex.sub_re] at he
  change |x.re| ≤ _ at hx
  change |w.re| ≤ _
  linarith [abs_sub_abs_le_abs_sub w.re x.re]

theorem Tube.residual_diff (h : Tube q p β M) (hb : 2000 ≤ β) (a b : Bool)
    (hx : x ∈ wall (β/8)) (hy : y ∈ wall (β/8)) :
    DifferentiableAt ℂ (fun w => residual q p b (axes a w y)) x := by
  have hlo : β/8 ≤ 99*β/100 := by linarith
  have hz := h.entire _ (strip_axes a (le_trans hx hlo) (le_trans hy hlo))
  apply (diff_axis hz b).sub
  unfold lead axes
  split_ifs <;> fun_prop

theorem Tube.residual_deriv (h : Tube q p β M) (hb : 2000 ≤ β) (a b : Bool)
    (hx : x ∈ wall (β/10)) (hy : y ∈ wall (β/10)) :
    ‖deriv (fun w => residual q p b (axes a w y)) x‖ ≤ tiny β M := by
  have hy' : y ∈ wall (β/8) := wall_room hb hy (Metric.mem_closedBall_self zero_le_one)
  have hd : DifferentiableOn ℂ (fun w => residual q p b (axes a w y)) (wall (β/8)) :=
    fun _ hw => (h.residual_diff hb a b hw hy').differentiableWithinAt
  rw [← div_one (tiny β M)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (hd.diffContOnCl_ball (wall_room hb hx))
  intro w hw
  have hw' : w ∈ wall (β/8) := wall_room hb hx (Metric.sphere_subset_closedBall hw)
  by_cases hba : b = a
  · subst a; exact h.minor hb hw' hy' b
  have he : b = !a := by cases a <;> cases b <;> first | rfl | contradiction
  rw [axes_rev,← he]
  exact h.minor hb hy' hw' b

theorem Tube.one_change (h : Tube q p β M) (hb : 2000 ≤ β) (a b : Bool)
    (hx : x ∈ wall (β/10)) (hy : y ∈ wall (β/10)) {w : ℂ} (hw : w ∈ wall (β/10)) :
    ‖residual q p b (axes a w y) - residual q p b (axes a x y)‖ ≤ tiny β M * ‖w-x‖ := by
  have hi : wall (β/10) ⊆ wall (β/8) :=
    fun _ ht => wall_room hb ht (Metric.mem_closedBall_self zero_le_one)
  exact Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun u => residual q p b (axes a u y))
    (fun _ ht => h.residual_diff hb a b (hi ht) (hi hy))
    (fun _ ht => h.residual_deriv hb a b ht hy) (wall_convex _) hx hw

theorem Tube.two_changes (h : Tube q p β M) (hb : 2000 ≤ β) (b : Bool)
    {w : Source} (hz : ∀ a, z a ∈ wall (β/10)) (hw : ∀ a, w a ∈ wall (β/10)) :
    ‖residual q p b z - residual q p b w‖ ≤
      tiny β M * (‖z false - w false‖ + ‖z true - w true‖) := by
  have h₁ := h.one_change hb false b (hw false) (hw true) (hz false)
  have h₂ := h.one_change hb true b (hw true) (hz false) (hz true)
  rw [show axes false (w false) (w true) = w from axes_eq w false,
    axes_rev false,Bool.not_false] at h₁
  rw [show axes true (z true) (z false) = z from axes_eq z true] at h₂
  rw [← dist_eq_norm,mul_add,add_comm]
  exact (dist_triangle _ _ _).trans (add_le_add (by rw [dist_eq_norm]; exact h₂)
    (by rw [dist_eq_norm]; exact h₁))

def susceptibility (q : J → Q) (p : J → ℂ) (b : Bool) (x : ℂ) :=
  (activity q p b true:ℂ) * cexp x + (activity q p b false:ℂ) * cexp (-x)

theorem lead_deriv (q : J → Q) (p : J → ℂ) (b : Bool) (x : ℂ) :
    HasDerivAt (lead q p b) (susceptibility q p b x) x := by
  have h := ((Complex.hasDerivAt_exp x).const_mul (activity q p b true:ℂ)).fun_sub
    ((hasDerivAt_id' x).neg.cexp.const_mul (activity q p b false:ℂ))
  simpa [lead,susceptibility] using! h

theorem Tube.susceptibility_error (h : Tube q p β M) (hb : 2000 ≤ β) (b : Bool)
    (hx : x ∈ wall (β/10)) (hy : y ∈ wall (β/10)) :
    let z := axes b x y
    ‖spread q p b (mean q p b z) z / series q p z - susceptibility q p b x‖ ≤ tiny β M := by
  have hl : β/10 ≤ 99*β/100 := by linarith
  have ht := (mean_deriv (h.entire _ (strip_axes b (le_trans hx hl)
    (le_trans hy hl)))).fun_sub (lead_deriv q p b x)
  have h₁ := h.residual_deriv hb b b hx hy
  simp only [residual,axes_self] at h₁
  rwa [ht.deriv] at h₁

end Exciton.Cold
