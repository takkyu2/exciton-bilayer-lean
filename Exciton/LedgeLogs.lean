module

public import Exciton.LedgeScale

/-! The projected logarithm follows a common-saddle slope, and its symmetric difference is quadratic. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem mass_error {p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (he : ‖p-q‖ ≤ c) (hs : 1/2 ≤ ‖q‖) (hc : c ≤ 1/4) :
    |logMass p-logMass q| ≤ 4*c := by
  have hd : ‖p/q-1‖ ≤ 2*c := by
    rw [div_sub_one hq,norm_div,div_le_iff₀ (norm_pos_iff.mpr hq)]
    nlinarith [norm_nonneg (p-q)]
  rw [← mass_div hp hq,logMass]
  exact (Knots.log_near (div_ne_zero hp hq) (by linarith)).trans (by linarith)

def arcLevel (R : ℝ) (f : ℂ → ℂ) := logMass (arc f (Real.pi*R) 0)

theorem Shape.arc_slope (hf : Shape f M δ R) (hg : Shape g M δ R) (t : Tight M δ R r)
    (ha : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ driftSize M r) :
    |arcLevel R g-arcLevel R f-(height g hf.center-height f hf.center)| ≤ r/10^13 := by
  have h₁ := (hf.first_arc hg t.volume t.tail t.bend_pos.le (t.drift_pos hf.positive)
    t.drift_small ha).trans (t.first_price hf.positive)
  have h₂ : 1/2 ≤ ‖g hf.center/f hf.center‖ := by
    have ht := hg.ratio_top hf hf.central t.drift_small
      (fun z hz => (abs_sub_comm _ _).trans_le (ha z hz))
    rw [← inv_div,norm_inv,inv_le_iff_one_le_mul₀
      (norm_pos_iff.mpr (div_ne_zero (hg.real_ne hf.central) (hf.real_ne hf.central)))] at ht
    linarith
  have hh := mass_error (div_ne_zero (hg.arc_ne t.volume) (hf.arc_ne t.volume))
    (div_ne_zero (hg.real_ne hf.central) (hf.real_ne hf.central)) h₁ h₂ (by linarith [t.unit])
  rw [mass_div (hg.arc_ne t.volume) (hf.arc_ne t.volume),mass_div (hg.real_ne hf.central)
    (hf.real_ne hf.central)] at hh
  exact hh.trans (by linarith [t.pos])

theorem Shape.arc_second (hf : Shape f M δ R) (hg : Shape g M δ R) (hh : Shape h M δ R)
    (hf₀ : 0 < f 0) (hg₀ : 0 < g 0) (hh₀ : 0 < h 0) (t : Tight M δ R r)
    (ha : ∀ z, ‖z‖ ≤ 2 → |height g z-height f z| ≤ driftSize M r)
    (hb : ∀ z, ‖z‖ ≤ 2 → |height h z-height f z| ≤ driftSize M r)
    (hp : ∀ z, ‖z‖ ≤ 2 → |height g z+height h z-2*height f z| ≤ bendSize r) :
    |arcLevel R g+arcLevel R h-2*arcLevel R f| ≤ r^2/10^12 := by
  have h₁ := (hf.paired_arc hg hh hf₀ hg₀ hh₀ (t.drift_pos hf.positive) t.drift_small
    t.bend_pos t.bend_small ha hb hp t.volume t.tail).trans (t.second_price hf.positive)
  rw [norm_sub_rev] at h₁
  have ht := mass_error (mul_ne_zero (div_ne_zero (hg.arc_ne t.volume) (hf.arc_ne t.volume))
    (div_ne_zero (hh.arc_ne t.volume) (hf.arc_ne t.volume))) one_ne_zero h₁ (by norm_num)
    (by nlinarith [t.unit,t.pos])
  rw [mass_mul (div_ne_zero (hg.arc_ne t.volume) (hf.arc_ne t.volume))
    (div_ne_zero (hh.arc_ne t.volume) (hf.arc_ne t.volume)),
    mass_div (hg.arc_ne t.volume) (hf.arc_ne t.volume),
    mass_div (hh.arc_ne t.volume) (hf.arc_ne t.volume),
    show logMass 1 = 0 by simp [logMass]] at ht
  unfold arcLevel
  rw [abs_le]
  constructor <;> nlinarith [abs_le.mp ht]

end Exciton.Glide
