module

public import Exciton.SunCircle

/-! The number of translates is chosen from the coupling alone. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def deep (d : ℝ) := 512 ≤ d ∧ 1000000*d^26*exp (-d) ≤ 1 ∧ 9*d^9 ≤ exp (d/4)

theorem deep_eventually : ∀ᶠ d in atTop, deep d := by
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 26).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000000))
  have he' := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 9).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/(9*4^9)))
  filter_upwards [eventually_ge_atTop (512:ℝ),he,
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4)).eventually he'] with d hd ht hu
  refine ⟨hd,by linarith only [ht],?_⟩
  change (d/4)^9*exp (-(d/4)) < _ at hu
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)] at hu
  linarith only [hu]

structure Scale (R h : ℝ) (n : ℕ) (d : ℝ) : Prop where
  large : deep d
  power : R = d^8
  lo : 1 ≤ 2*d*h
  hi : d*h ≤ 1
  cap : (n:ℝ) ≤ 9*d^9
  mesh : Mesh R h n

theorem choose_scale (hd : deep d) : ∃ n h, Scale (d^8) h n d := by
  have h₀ : 1 ≤ d := by linarith only [hd.1]
  have h₁ : 0 < d := by linarith
  let L := period (d^8)
  have hl : 0 < L := period_pos (by positivity)
  let n := ⌈L*d⌉₊
  have ha : L*d ≤ (n:ℝ) := Nat.le_ceil _
  have hb : (n:ℝ) < L*d+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) ha
  have ht : 1 ≤ d^9 := one_le_pow₀ h₀
  have hh : L*d = 2*π*d^9 := by unfold L period; ring
  refine ⟨n,L/n,hd,rfl,?_,?_,?_,by positivity,by positivity,mul_div_cancel₀ _ hp.ne'⟩
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    rw [hh] at hb
    linarith only [hb,hh,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity : 0 ≤ d^9),ht]
  · rw [← mul_div_assoc,div_le_one hp,mul_comm]
    exact ha
  rw [hh] at hb
  linarith only [ht,hb,mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ d^9)]

theorem large_scale : ∀ᶠ R in atTop, ∃ (d : ℝ) (n : ℕ) (h : ℝ), Scale R h n d := by
  obtain ⟨D,hD⟩ := eventually_atTop.1 deep_eventually
  filter_upwards [eventually_ge_atTop ((max D 1)^8)] with R hR
  have hr : 0 ≤ R := (by positivity : 0 ≤ (max D 1)^8).trans hR
  let d := R ^ ((8:ℕ):ℝ)⁻¹
  have hd : 0 ≤ d := by unfold d; positivity
  have h₁ : d^8 = R := Real.rpow_inv_natCast_pow hr (by decide)
  have h₂ : D ≤ d := by
    by_contra! ht
    exact (pow_lt_pow_left₀ (ht.trans_le (le_max_left D 1)) hd (by decide : 8 ≠ 0)).not_ge
      (hR.trans h₁.ge)
  obtain ⟨n,h,hs⟩ := choose_scale (hD d h₂)
  rw [h₁] at hs
  exact ⟨d,n,h,hs⟩

end Exciton.Solis
