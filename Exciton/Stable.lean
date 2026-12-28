module

public import Exciton.Integrate

/-! Complex seam angles. At any fixed volume the zero-charge partition function remains zero-free at sufficiently low temperatures. No positivity of the complex weights is used. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open intervalIntegral
variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {θ : Tilt} {t : ℝ}

structure Stable (q : J → Q) (p : J → ℂ) (β M : ℝ) : Prop where
  beta : 2000 ≤ β
  entire : ∀ z, Strip β z → series q p z ≠ 0
  bound : ∀ z, Strip β z → ∀ b, ‖mean q p b z‖ ≤ M
  center : ∀ y : ℂ, |y.re| ≤ 99*β/100 → ∀ b,
    cyl (fun x => mean q p b (axes b x y)) 0 0 = 0

theorem Stable.inner (h : Stable q p β M) (hr : r+1 ≤ 99*β/100)
    (hz : ∀ b, |(z b).re| ≤ r) (b : Bool) :
    ‖mean q p b z‖ ≤ 4*M*Real.exp (r-99*β/100) := by
  let y := z (!b)
  have hy : |y.re| ≤ 99*β/100 := (hz _).trans (by linarith)
  have hf : Band (fun x => mean q p b (axes b x y)) (99*β/100) M :=
    ⟨periodic_axis _ _ _ _ _,fun _ hx => diff_axis (h.entire _ (strip_axes b hx hy)) b,
      fun _ hx => h.bound _ (strip_axes b hx hy) b⟩
  have ht := hf.central (hz b) hr
  rw [h.center _ hy,sub_zero,show axes b (z b) y = z from axes_eq z b] at ht
  exact ht

theorem path_strip (hb : 0 ≤ β) (θ : Tilt) (t : ℝ) : Strip β (path 0 θ t) := by
  intro b
  rw [path_re,Pi.zero_apply,abs_zero]
  positivity

def coldEnough (β M : ℝ) := 4*M*Real.exp (0-99*β/100) ≤ 1/64

theorem eventually_coldEnough (M : ℝ) : ∀ᶠ β in atTop, coldEnough β M := by
  have hh : Tendsto (fun β : ℝ => 99*β/100) atTop atTop := by
    simp_rw [show ∀ β : ℝ, 99*β/100 = β*(99/100) from fun β => by ring]
    exact tendsto_id.atTop_mul_const (by norm_num)
  have ht := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hh).const_mul (4*M)
  rw [mul_zero] at ht
  simpa only [coldEnough,zero_sub,Function.comp_apply] using
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/64))

theorem Stable.close (h : Stable q p β M) (hc : coldEnough β M)
    (hθ : ∀ b, |θ b| ≤ π) :
    ‖series q p (path 0 θ 1) - series q p 0‖ ≤ ‖series q p 0‖ / 4 := by
  have hn (t : ℝ) := h.entire _ (path_strip (by linarith [h.beta]) θ t)
  let I₀ := ∫ t in (0:ℝ)..1, velocitySum q p 0 θ t
  have he : series q p (path 0 θ 1) = series q p 0 * cexp I₀ := by
    have h₀ : atReal 0 = 0 := by funext b; simp [atReal]
    simpa only [path_zero,h₀] using solve_exp (f := fun t => series q p (path 0 θ t))
      (fun t => ray_deriv (hn t)) (ray_cont hn) 1
  have hm (t : ℝ) (b : Bool) :
      ‖(θ b:ℂ)*I*mean q p b (path 0 θ t)‖ ≤ 1/16 := by
    rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hl := (h.inner (z := path 0 θ t) (r := 0) (by linarith [h.beta])
      (by intro b'; simp) b).trans hc
    exact (mul_le_mul ((hθ b).trans pi_lt_four.le) hl (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have hi : ‖I₀‖ ≤ 1/8 := by
    refine (norm_integral_le_of_norm_le_const (C := 1/8) ?_).trans (by norm_num)
    intro t _
    exact (norm_add_le ..).trans ((add_le_add (hm t false) (hm t true)).trans_eq (by norm_num))
  rw [he,← mul_sub_one,norm_mul,div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (Complex.norm_exp_sub_one_le (hi.trans (by norm_num))).trans (by linarith)

theorem mean_bound {f : Tilt → ℂ} {c : ℂ} (hf : Continuous f)
    (he : sqInt f = (turn:ℂ)^2 * c)
    (hb : ∀ θ : Tilt, (∀ b, |θ b| ≤ π) → ‖f θ‖ ≤ M) : ‖c‖ ≤ M := by
  have h := (sqInt_norm hf).trans (sqInt_mono hf.norm (g := fun _ => M) continuous_const hb)
  have hc : sqInt (fun _ => M) = turn^2 * M := by
    simp [sqInt,rowInt,turn]
    ring
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by unfold turn; positivity),hc] at h
  exact le_of_mul_le_mul_left h (by unfold turn; positivity)

theorem Stable.selection (h : Stable q p β M) (hc : coldEnough β M) :
    ‖selected q p - series q p 0‖ ≤ ‖series q p 0‖ / 4 := by
  apply mean_bound (f := fun θ => series q p (path 0 θ 1) - series q p 0)
    ((series_cont q p 0).sub continuous_const) _ (fun _ => h.close hc)
  simp_rw [sub_eq_add_neg]
  rw [sqInt_add (series_cont q p 0) continuous_const,square_series,mul_add]
  congr 1
  simp [sqInt,rowInt,turn,Complex.real_smul]
  ring

theorem Stable.nonzero (h : Stable q p β M) (hc : coldEnough β M) : selected q p ≠ 0 := by
  have hz : Strip β 0 := by intro b; simp; linarith [h.beta]
  intro he
  have hs := h.selection hc
  rw [he,zero_sub,norm_neg] at hs
  linarith [norm_pos_iff.mpr (h.entire _ hz)]

theorem Stable.coefficient (h : Stable q p β M) (hc : coldEnough β M) :
    CoefficientBound q p β 2 := by
  intro r B hB hr
  refine mean_bound (series_cont q r 0) (square_series ..) fun θ hθ => ?_
  have ht := hr _ (path_strip (by linarith [h.beta]) θ 1)
  refine ht.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hB
  have hu := (norm_sub_norm_le ..).trans (h.close hc hθ)
  have hl := h.selection hc
  rw [norm_sub_rev] at hl
  linarith [(norm_sub_norm_le ..).trans hl,norm_nonneg (series q p 0)]

end Exciton.Cold
