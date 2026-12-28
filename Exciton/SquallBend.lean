module

public import Exciton.SquallFull
public import Exciton.Curvature

/-! A local centered difference suffices to test the actual thermodynamic curvature. -/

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


variable {R F₀ : ℝ → ℝ} {β a₀ : ℝ}

theorem local_second (hd : ContDiff ℝ 2 F₀) (hm : IsLocalMin F₀ 0) :
    0 ≤ deriv (deriv F₀) 0 := by
  by_contra! hn
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp
    (deriv_smooth hd 0).hasDerivAt).2
  have hb : ∀ᶠ t in 𝓝[>] (0:ℝ), F₀ 0 ≤ F₀ t := Filter.Eventually.filter_mono
    nhdsWithin_le_nhds hm
  obtain ⟨ε,hε,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h.eventually (gt_mem_nhds hn)).and hb)
  change 0 < ε at hε
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope F₀ (show 0 < ε/2 by linarith)
    hd.continuous.continuousOn ((hd.differentiable (by norm_num)).differentiableOn)
  have hc' : c ∈ Set.Ioo 0 ε := ⟨hc.1,by linarith only [hc.2,hε]⟩
  have hh : slope (deriv F₀) 0 c < 0 := (hlt hc').1
  have h₀ : ε/2 ∈ Set.Ioo (0:ℝ) ε := ⟨by linarith,by linarith⟩
  have hv : F₀ 0 ≤ F₀ (ε/2) := (hlt h₀).2
  rw [slope_def_field,hm.deriv_eq_zero,sub_zero,sub_zero,div_lt_iff₀ hc.1,
    zero_mul,he] at hh
  exact (div_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h₀.1.le)).not_gt hh

theorem quadratic_test (hd : ContDiff ℝ 2 F₀)
    (hs : ∀ᶠ t in 𝓝 (0:ℝ), 2*F₀ 0 + a₀*t^2 ≤ F₀ t + F₀ (-t)) :
    a₀ ≤ deriv (deriv F₀) 0 := by
  let A (t : ℝ) := F₀ t + F₀ (-t) - a₀*t^2
  have hm : IsLocalMin A 0 := by
    filter_upwards [hs] with t ht
    simp only [A,neg_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    linarith
  have ha : ContDiff ℝ 2 A := by unfold A; fun_prop
  have hh := local_second ha hm
  have h₁ (t : ℝ) : HasDerivAt A (deriv F₀ t - deriv F₀ (-t) - 2*a₀*t) t := by
    have hf := hd.differentiable (by norm_num)
    have hn : DifferentiableAt ℝ (fun x => F₀ (-x)) t := (hf _).comp _ differentiableAt_id.neg
    have hl := (((hf t).hasDerivAt.fun_add hn.hasDerivAt).fun_sub
      (((hasDerivAt_id' t).pow 2).const_mul a₀))
    rw [deriv_comp_neg] at hl
    convert hl using 1
    ring
  have hn : DifferentiableAt ℝ (fun x => deriv F₀ (-x)) 0 :=
    (deriv_smooth hd _).comp _ differentiableAt_id.neg
  have ht := ((deriv_smooth hd 0).hasDerivAt.fun_sub hn.hasDerivAt).fun_sub
    ((hasDerivAt_id' 0).const_mul (2*a₀))
  rw [deriv_comp_neg,neg_zero] at ht
  rw [show deriv A = _ from funext fun t => (h₁ t).deriv,ht.deriv] at hh
  linarith

theorem log_pair (hb : 0 < β) (hp : ∀ t, 0 < R t)
    (hs : R t + R (-t) ≤ (2-a₀*t^2) * R 0) :
    2*(-Real.log (R 0)/β) + a₀/β*t^2 ≤ -Real.log (R t)/β + -Real.log (R (-t))/β := by
  have h (t : ℝ) := Real.log_le_sub_one_of_pos (div_pos (hp t) (hp 0))
  simp only [Real.log_div (hp _).ne' (hp 0).ne'] at h
  have he : Real.log (R t) + Real.log (R (-t)) - 2*Real.log (R 0) ≤ -a₀*t^2 := by
    have hu := (div_le_iff₀ (hp 0)).mpr hs
    rw [add_div] at hu
    linarith only [hu,h t,h (-t)]
  field_simp
  linarith


end Exciton.Glaze
