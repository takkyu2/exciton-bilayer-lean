module

public import Exciton.Levels
public import Exciton.ComplexCurrent

/-! The selected canonical sector attains the full minimum after the chemical shift. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital
open scoped ComplexOrder

variable {J L : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype L] [DecidableEq L] [Nonempty L]
    {A : Mat J} {B : Mat L} {a b C : ℝ}

def thermal (A : Mat J) (β : ℝ) := (exp ((-β) • A)).trace.re

theorem hot (h : A.IsHermitian) (β : ℝ) : 0 < thermal A β :=
  (Complex.pos_iff.mp (exp_positive (h.smul (by simp [IsSelfAdjoint]))).trace_pos).1

theorem thermal_rate (h : A.IsHermitian) (a : ℝ) (hc : 0 < C) :
    Tendsto (fun β : ℝ => -Real.log (C * (Real.exp (β*a) * thermal A β)) / β)
      atTop (𝓝 (bottom h - a)) := by
  have ht := ((cool_free h).sub_const a).sub (tendsto_const_nhds (x := Real.log C) |>.div_atTop tendsto_id)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
  have hn := hot h β
  simp only [id_eq,Real.log_mul hc.ne' (mul_pos (Real.exp_pos _) hn).ne',
    Real.log_mul (Real.exp_pos _).ne' hn.ne',Real.log_exp]
  unfold thermal
  field_simp
  ring

theorem rate_le (h : A.IsHermitian) (k : B.IsHermitian) (hc : 0 < C)
    (he : ∀ᶠ β in atTop, Real.exp (β*a)*thermal A β ≤ C*(Real.exp (β*b)*thermal B β)) :
    bottom k - b ≤ bottom h - a := by
  refine le_of_tendsto_of_tendsto (thermal_rate k b hc) (thermal_rate h a one_pos) ?_
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with β hβ hp
  rw [one_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg
    (Real.log_le_log (mul_pos (Real.exp_pos _) (hot h _)) hβ)) hp.le

variable {X : Type} [Fintype X] [DecidableEq X]
    {K : Op (Mode X)} {d : Pairing X}

theorem compare_ground (h : K.IsHermitian) (k : A.IsHermitian)
    (hc : ∀ β : ℝ, traceAt d 0 (exp (β • K)) = (Real.exp (β*a):ℂ) * thermal A β)
    (hs : ∀ᶠ β in atTop, ‖selected (qsum d) (weights K β) -
      series (qsum d) (weights K β) 0‖ ≤ ‖series (qsum d) (weights K β) 0‖ / 4) :
    bottom k = bottom h.neg + a := by
  have ht : ∀ᶠ β in atTop,
      thermal (-K) β ≤ 2*(Real.exp (β*a)*thermal A β) ∧
      Real.exp (β*a)*thermal A β ≤ 2*thermal (-K) β := by
    filter_upwards [hs] with β hβ
    have he : series (qsum d) (weights K β) 0 = partition K β := series_zero ..
    rw [he,selected_trace,hc,← Complex.ofReal_mul] at hβ
    have h₁ := (norm_sub_norm_le ..).trans hβ
    rw [norm_sub_rev] at hβ
    have h₂ := (norm_sub_norm_le ..).trans hβ
    have hz := hot k β
    have hu : thermal (-K) β = (partition K β).re := by
      rw [thermal,neg_smul,smul_neg,neg_neg]; rfl
    rw [partition_norm h,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (mul_pos (Real.exp_pos _) hz)] at h₁ h₂
    rw [← hu] at h₁ h₂
    constructor <;> linarith
  have hl := rate_le (a := (0:ℝ)) (b := a) h.neg k (by norm_num : (0:ℝ) < 2)
    (ht.mono fun β he => by simpa using he.1)
  have hr := rate_le (a := a) (b := (0:ℝ)) k h.neg (by norm_num : (0:ℝ) < 2)
    (ht.mono fun β he => by simpa using he.2)
  linarith

end Exciton.Cold
