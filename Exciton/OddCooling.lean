module

public import Exciton.ProjectiveTube

/-! An odd subdivision gives one zero-free neighborhood at every sufficiently low temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Filter Topology Metric
variable {I : Type} [Fintype I] [DecidableEq I] {P A B V : Mat I} {d u t β : ℝ}

theorem split_time (h : 0 < t) (hb : t ≤ β) :
    ∃ n : ℕ, ∃ u ∈ Set.Icc t (3*t), ((2*n+1:ℕ):ℝ) * u = β := by
  let n := ⌊(β-t)/(2*t)⌋₊
  have h₀ : (n:ℝ) ≤ (β-t)/(2*t) :=
    Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have h₁ : (β-t)/(2*t) < n+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at h₀
  rw [div_lt_iff₀ (by positivity)] at h₁
  let k := ((2*n+1:ℕ):ℝ)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨n,β/k,⟨(le_div_iff₀ hk).mpr ?_,(div_le_iff₀ hk).mpr ?_⟩,mul_div_cancel₀ _ hk.ne'⟩
  · unfold k
    push_cast
    nlinarith
  unfold k
  push_cast
  nlinarith

theorem many_powers (hp : Pin P) {f : ℂ → Mat I} (hf : Continuous f)
    {e : ℝ} (hl : Tendsto (fun t : ℝ => (Real.exp (t*e):ℂ) • exp (t • f 0)) atTop (𝓝 P)) :
    ∃ d > 0, ∃ r > 0, ∀ᶠ (β : ℝ) in atTop, ∀ z : ℂ, ‖z‖ ≤ r → near P d (exp (β • f z)) := by
  obtain ⟨d,hd,ht⟩ := hp.tube
  obtain ⟨ε,hε,hε'⟩ := Metric.nhds_basis_ball.eventually_iff.mp ht
  obtain ⟨t,hh⟩ := eventually_atTop.1
    ((hl.eventually (ball_mem_nhds P hε)).and (eventually_gt_atTop (0:ℝ)))
  have ht' : 0 < t := (hh t le_rfl).2
  let M := fun z : ℂ × ℝ => (Real.exp (z.2*e):ℂ) • exp (z.2 • f z.1)
  have hc : Continuous M := by
    unfold M
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_snd.mul continuous_const))).smul
      (exp_continuous.comp (continuous_snd.smul (hf.comp continuous_fst)))
  have hx : ∀ᶠ z in 𝓝 (0:ℂ), ∀ u ∈ Set.Icc t (3*t), M (z,u) ∈ ball P ε :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu =>
      (hc.tendsto (0,u)).eventually (isOpen_ball.eventually_mem (hh u hu.1).1)
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.eventually_iff.mp hx
  refine ⟨d,hd,r,hr,?_⟩
  filter_upwards [eventually_ge_atTop t] with β hβ z hz
  obtain ⟨n,u,hu,he⟩ := split_time ht' hβ
  have hm := hε' (hr' (show z ∈ closedBall (0:ℂ) r by simpa using hz) u hu)
  have hn := odd hm.1 hm.2 n
  have hne : (Real.exp (u*e):ℂ) ^ (2*n+1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  unfold M at hn
  rw [smul_pow,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,he] at hn
  simpa only [inv_smul_smul₀ hne] using near_scale hn (inv_ne_zero hne)

end EdgeLimit

end Exciton
