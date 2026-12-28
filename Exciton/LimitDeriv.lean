module

public import Mathlib

/-! Interchanging a limit and one derivative via uniform second derivative bounds. A compactness argument only for the scalar derivative at the one point is enough. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

def innerInterval := Set.Ioo (-(1/4) : ℝ) (1/4)

variable {f g j : ℝ → ℝ} {x y C D : ℝ}

theorem local_slope (hx : x ∈ innerInterval) (hy : y ∈ innerInterval) (hn : y ≠ x)
    (hf : ∀ z ∈ innerInterval, HasDerivAt f (g z) z) :
    ∃ c ∈ innerInterval, g c = slope f x y ∧ ‖c-x‖ ≤ ‖y-x‖ := by
  have aux (a b : ℝ) (ha : a ∈ innerInterval) (hb : b ∈ innerInterval) (hl : a < b) :
      ∃ c ∈ innerInterval, g c = slope f a b ∧ a < c ∧ c < b := by
    have hs : Set.Icc a b ⊆ innerInterval :=
      fun _ h => ⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hl
      (fun t ht => (hf t (hs ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hs (Set.Ioo_subset_Icc_self ht)))
    exact ⟨c,hs (Set.Ioo_subset_Icc_self hc),he.trans (slope_def_field ..).symm,hc⟩
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨c,hc,he,hl,hr⟩ := aux y x hy hx h
    rw [slope_comm]
    exact ⟨c,hc,he,by
      rw [norm_sub_rev,norm_sub_rev y,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr hr),abs_of_pos (sub_pos.mpr h)]
      linarith⟩
  obtain ⟨c,hc,he,hl,hr⟩ := aux x y hx hy h
  exact ⟨c,hc,he,by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hl),abs_of_pos (sub_pos.mpr h)]
    linarith⟩

theorem local_remainder (hx : x ∈ innerInterval) (hy : y ∈ innerInterval) (hn : y ≠ x)
    (hf : ∀ z ∈ innerInterval, HasDerivAt f (g z) z)
    (hg : ∀ z ∈ innerInterval, HasDerivAt g (j z) z)
    (hj : ∀ z ∈ innerInterval, ‖j z‖ ≤ D) (hd : 0 ≤ D) :
    ‖slope f x y - g x‖ ≤ D * ‖y-x‖ := by
  obtain ⟨c,hc,he,hl⟩ := local_slope hx hy hn hf
  rw [← he]
  exact ((convex_Ioo ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hg z hz).hasDerivWithinAt) hj hx hc).trans
    (mul_le_mul_of_nonneg_left hl hd)

variable {F G J : ℝ → ℝ → ℝ}

theorem local_deriv_limit (hx : x ∈ innerInterval)
    (hl : ∀ y ∈ innerInterval, Tendsto (fun β => F β y) atTop (𝓝 (f y)))
    (hd : 0 ≤ D)
    (ht : ∀ᶠ β in atTop, ∀ z ∈ innerInterval, HasDerivAt (F β) (G β z) z ∧
      HasDerivAt (G β) (J β z) z ∧ ‖G β z‖ ≤ C ∧ ‖J β z‖ ≤ D) :
    DifferentiableAt ℝ f x ∧ Tendsto (fun β => G β x) atTop (𝓝 (deriv f x)) := by
  have aux (u : Ultrafilter ℝ) (hu : (u:Filter ℝ) ≤ atTop) :
      ∃ a, HasDerivAt f a x ∧ Tendsto (fun β => G β x) (u:Filter ℝ) (𝓝 a) := by
    have hs : ↑(Ultrafilter.map (fun β => G β x) u) ≤ 𝓟 (Set.Icc (-C) C) := by
      rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
      exact (ht.filter_mono hu).mono fun β h => abs_le.mp ((h x hx).2.2.1)
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hs
    rw [Ultrafilter.coe_map] at ha
    have hl' : Tendsto (fun β => G β x) (u:Filter ℝ) (𝓝 a) := ha
    refine ⟨a,?_,hl'⟩
    rw [hasDerivAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun y => D * ‖y-x‖) (𝓝[≠] x) (𝓝 0) := by
      simpa using! ((tendsto_nhdsWithin_of_tendsto_nhds (s := {x}ᶜ) (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)).sub_const x).norm.const_mul D
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
      (.of_forall fun _ => norm_nonneg _)
    have hy : innerInterval ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hy,self_mem_nhdsWithin] with y h₁ h₂
    have hh : Tendsto (fun β => slope (F β) x y) atTop (𝓝 (slope f x y)) := by
      simp_rw [slope_def_field]
      exact ((hl y h₁).sub (hl x hx)).div_const _
    apply le_of_tendsto (((hh.mono_left hu).sub hl').norm)
    exact (ht.filter_mono hu).mono fun β h => local_remainder hx h₁ h₂
      (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.1) (fun z hz => (h z hz).2.2.2) hd
  constructor
  · obtain ⟨a,ha,_⟩ := aux _ (Ultrafilter.of_le atTop)
    exact ha.differentiableAt
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨a,ha,ht'⟩ := aux u hu
  rw [ha.deriv]
  exact ht'

end Exciton.Cold
