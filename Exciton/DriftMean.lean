module

public import Exciton.DriftPixel

/-! Convergence of the normalized cubical Riemann sums for an arbitrary finite set of sites. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology
variable {I : Type} [Fintype I] {g : I → Fin m} {u : I → ℝ} {F : (I → ℝ) → ℝ} {ε : ℝ}


theorem cube_inside (I : Type) : cube I ⊆ Set.Icc 0 1 :=
  fun _ hx => ⟨fun i => (mem_cube.mp hx i).1,fun i => (mem_cube.mp hx i).2.le⟩

theorem pixel_close (hm : 0 < m) (hu : u ∈ pixel m g) : dist (corner m g) u < 1/(m:ℝ) := by
  rw [dist_pi_lt_iff (by positivity)]
  intro i
  have hi := (Set.mem_pi.mp hu) i (Set.mem_univ _)
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hi.1),sub_lt_iff_lt_add]
  have he := hi.2
  rw [add_div] at he
  rw [add_comm]
  exact he

theorem pixel_error (hm : 0 < m) (hc : Continuous F)
    (he : ∀ u ∈ pixel m g, dist (F (corner m g)) (F u) ≤ ε) :
    |F (corner m g)/(m:ℝ)^Fintype.card I - ∫ u in pixel m g, F u| ≤
      ε/(m:ℝ)^Fintype.card I := by
  have hv : MeasureTheory.volume (pixel m g) < ⊤ :=
    (measure_mono ((pixel_sub hm g).trans (cube_inside I))).trans_lt
      (isCompact_Icc.measure_lt_top)
  have hh := norm_setIntegral_le_of_norm_le_const (f:=fun u => F (corner m g) - F u) hv
    (fun u hu => by rw [← dist_eq_norm]; exact he u hu)
  rw [integral_sub (integrableOn_const hv.ne) ((cube_int hc).mono_set (pixel_sub hm g)),
    setIntegral_const,pixel_volume hm,smul_eq_mul,Real.norm_eq_abs] at hh
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm _ (F (corner m g))] using hh

variable [DecidableEq I]

def boxMean (m : ℕ) (F : (I → ℝ) → ℝ) :=
  (∑ g : I → Fin m, F (corner m g)) / (m:ℝ)^Fintype.card I

theorem box_limit (hc : Continuous F) :
    Tendsto (fun m => boxMean m F) atTop (𝓝 (∫ t in cube I, F t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hc.continuousOn
      (s:=Set.Icc (0:I → ℝ) 1))) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,tendsto_one_div_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hδ)] with m hm hδ'
  have he (g : I → Fin m) := pixel_error (ε:=ε/2) (g:=g) hm hc (fun u hu =>
    (h _ (cube_inside I (corner_mem hm g)) _ (cube_inside I (pixel_sub hm g hu))
      ((pixel_close hm hu).trans hδ')).le)
  have hi : IntegrableOn F (⋃ g : I → Fin m, pixel m g) := by
    rw [pixel_spread I hm]; exact cube_int hc
  have hu := integral_iUnion pixel_meas (pixel_apart I hm) hi
  rw [pixel_spread I hm,tsum_fintype] at hu
  rw [Real.dist_eq,boxMean,hu,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans_lt ((sum_le_card_nsmul _ _ _ (fun g _ => he g)).trans_lt ?_)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  field_simp
  linarith

end Exciton.Boreas.Vortex.Drift
