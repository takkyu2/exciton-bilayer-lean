module

public import Exciton.Later

/-! The null space is stable under local densities and their first commutators. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {s t U β : ℝ}

theorem on_right {f : ℝ → ℂ} {z : ℂ} (hd : HasDerivAt f z 0)
    (h : ∀ᶠ x in 𝓝[>] (0:ℝ), f x = 0) : f 0 = 0 ∧ z = 0 := by
  have h₀ := tendsto_nhds_unique (hd.continuousAt.continuousWithinAt (s:=Set.Ioi 0))
    ((tendsto_const_nhds (x := (0:ℂ))).congr' (h.mono (fun _ e => e.symm)))
  refine ⟨h₀,tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [h] with x hx
  simp [slope_def_module,hx,h₀]

theorem Null.probe (h : Null K P β D) (hk : ContDiff ℝ ∞ K) (j : J)
    (W : ℝ → Mat I) (hw : Record K P β 0 W) :
    deriv (signal K β W (fun s => P j * D s)) 0 = 0 ∧
    deriv (signal K β W (fun s => (P j * K s - K s * P j) * D s)) 0 = 0 := by
  let F := fun s t => signal K β W (touch K D t (P j)) s
  have hf : Joint F := (traceLinearMap I ℝ ℂ).toContinuousLinearMap.contDiff.comp
    ((thermal ((hk.comp contDiff_fst).const_smul β)).mul ((hw.smooth hk |>.comp contDiff_fst).mul
      ((slide_joint hk (P j)).smooth.mul (h.smooth.comp contDiff_fst))))
  have hd (s : ℝ) : HasDerivAt (F s)
      (signal K β W (fun s => (P j * K s - K s * P j) * D s) s) 0 :=
    (traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((((slide_velocity (K s) (P j)).mul_const (D s)).const_mul (W s)).const_mul (exp (β • K s)))
  have ht := hf.turn 0 0
  simp only [(hd _).deriv] at ht
  have hright : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv (fun s => F s t) 0 = 0 := by
    obtain ⟨b,hb,hb'⟩ := hw.delay
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    simpa only [F,touch,signal_eq,Matrix.mul_assoc] using
      h.zero _ (.more ht.1 j (hb' t ht.2))
  have hz := on_right ht hright
  exact ⟨by simpa [F,signal_eq,touch,pick,slide] using hz.1,hz.2⟩

theorem Retains.occupation (hk : ContDiff ℝ ∞ K) (P : J → Mat I) (β : ℝ) (j : J) :
    Retains K P β (fun _ => P j) :=
  fun _ h => ⟨contDiff_const.mul h.smooth,fun _ hw => (h.probe hk j _ hw).1⟩

theorem Retains.velocity (hk : ContDiff ℝ ∞ K) (P : J → Mat I) (β : ℝ) (j : J) :
    Retains K P β (fun s => P j * K s - K s * P j) :=
  fun _ h => ⟨((contDiff_const.mul hk).sub (hk.mul contDiff_const)).mul h.smooth,
    fun _ hw => (h.probe hk j _ hw).2⟩

theorem Retains.mul (hm : Retains K P β M) (hn : Retains K P β N) :
    Retains K P β (fun s => M s * N s) := by
  intro D h
  simp only [Matrix.mul_assoc]
  exact hm _ (hn _ h)

theorem Retains.sub (hm : Retains K P β M) (hn : Retains K P β N)
    (hk : ContDiff ℝ ∞ K) : Retains K P β (fun s => M s - N s) := by
  intro D h
  have a := hm D h
  have b := hn D h
  simp only [Matrix.sub_mul]
  refine ⟨a.smooth.sub b.smooth,fun W hw => ?_⟩
  have hx := (((signal_smooth hk (hw.smooth hk) a.smooth β).differentiable (by simp) 0).hasDerivAt.fun_sub
    ((signal_smooth hk (hw.smooth hk) b.smooth β).differentiable (by simp) 0).hasDerivAt).deriv
  rw [a.zero W hw,b.zero W hw,sub_self] at hx
  simpa only [signal_eq,Matrix.mul_sub,trace_sub] using hx

theorem Retains.scale (hm : Retains K P β M) (hk : ContDiff ℝ ∞ K) (z : ℂ) :
    Retains K P β (fun s => z • M s) := by
  intro D h
  have a := hm D h
  simp only [Matrix.smul_mul]
  refine ⟨a.smooth.const_smul z,fun W hw => ?_⟩
  have hx := (((signal_smooth hk (hw.smooth hk) a.smooth β).differentiable (by simp) 0).hasDerivAt.const_mul z).deriv
  rw [a.zero W hw,mul_zero] at hx
  simpa only [signal_eq,Matrix.mul_smul,trace_smul,smul_eq_mul] using hx

end Winding

end Exciton
