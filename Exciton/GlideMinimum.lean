module

public import Exciton.GlideShape

/-! Choosing a real saddle for each finite box by a compact minimum, without an assumed convexity bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem floor_at (hx : |x| ≤ 1/4) :
    Real.exp (M*x^2/4-δ*M) ≤ ‖f x‖ := by
  have hz : ‖(x:ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  have hh := (hf.estimate _ hz).1
  have hq : ‖gauss M x‖ = Real.exp (M*x^2/4) := by
    rw [gauss,Complex.norm_exp]
    congr 1
    exact congrArg Complex.re (show (M:ℂ)*(x:ℂ)^2/4 = ((M*x^2/4:ℝ):ℂ) by push_cast; rfl)
  rw [norm_div,hq,le_div_iff₀ (Real.exp_pos _),← Real.exp_add,neg_add_eq_sub] at hh
  exact hh

theorem floor_simple (hx : |x| ≤ 1/4) :
    Real.exp (-(δ*M)) ≤ ‖f x‖ :=
  (Real.exp_le_exp.mpr (by have := hf.positive; linarith [show 0 ≤ M*x^2 by positivity])).trans
    (hf.floor_at hx)

theorem wall (hx : |x| = 1/4) : 1 < score f x := by
  have hh := (hf.estimate 0 (by simp)).2
  simp only [gauss,zero_pow (by norm_num : 2 ≠ 0),mul_zero,zero_div,Complex.exp_zero,div_one] at hh
  have he := congrArg (· ^ 2) hx
  rw [sq_abs] at he
  have ht : δ*M < M*x^2/4-δ*M := by
    rw [he]
    nlinarith [hf.positive,hf.small]
  have hp := (hh.trans_lt (Real.exp_lt_exp.mpr ht)).trans_le (hf.floor_at hx.le)
  rw [hf.ratio_norm hx.le] at hp
  by_contra! hl
  exact hp.not_ge (mul_le_of_le_one_left (norm_nonneg _) hl)

theorem slope (hx : |x| < 1/4) (hm : IsLocalMin (score f) x) :
    HasDerivAt f 0 (x:ℂ) := by
  let w := deriv f x
  have hd : HasDerivAt (fun z => f z / f 0) (w / f 0) (x:ℂ) :=
    (hf.smooth x).hasDerivAt.div_const _
  have hs : HasDerivAt (score f) (w / f 0).re x := hd.real_of_complex
  have he : (w / f 0).re = 0 := hm.hasDerivAt_eq_zero hs
  have hg : HasDerivAt (fun x : ℝ => f x / f 0) 0 x := by
    have he' : ((w / f 0).re : ℂ) = 0 := by rw [he,Complex.ofReal_zero]
    have hs' := hs.ofReal_comp
    rw [he'] at hs'
    apply hs'.congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
    exact (hf.score_real hy.le).symm
  have hw := hd.comp_ofReal.unique hg
  have hh : w = 0 := (div_eq_zero_iff.mp hw).resolve_right hf.active
  exact hh ▸ (show HasDerivAt f w (x:ℂ) from (hf.smooth x).hasDerivAt)

theorem saddle : ∃ x : ℝ, |x| < 1/4 ∧ HasDerivAt f 0 (x:ℂ) := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-(1/4):ℝ) (1/4)).Nonempty from ⟨0,by norm_num⟩) hf.continuous.continuousOn
  have ht : |x| < 1/4 := by
    apply lt_of_le_of_ne (abs_le.mpr hx)
    intro he
    have hh : score f x ≤ score f 0 := hm (show (0:ℝ) ∈ Set.Icc (-(1/4)) (1/4) by norm_num)
    rw [hf.score_zero] at hh
    exact (hf.wall he).not_ge hh
  have hv := abs_lt.mp ht
  exact ⟨x,ht,hf.slope ht (hm.isLocalMin (Icc_mem_nhds hv.1 hv.2))⟩

end Shape

end Glide

end Exciton
