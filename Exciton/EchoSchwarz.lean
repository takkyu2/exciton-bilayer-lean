module

public import Exciton.EchoDivide

/-! Two independent Schwarz estimates turn a cross ratio into a mixed finite difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Metric
variable {f : ℂ → ℂ → ℂ} {M : ℝ} {u v : ℂ}

def inner := ball (0:ℂ) (1/2)
theorem in_inner {z : ℂ} : z ∈ inner ↔ ‖z‖ < 1/2 := mem_ball_zero_iff
theorem origin : (0:ℂ) ∈ inner := in_inner.mpr (by norm_num)

theorem inside {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g inner) (h₀ : g 0 = 1)
    (hb : ∀ z ∈ inner, ‖g z-1‖ ≤ M) (hu : u ∈ inner) :
    ‖g u-1‖ ≤ 2*M * ‖u‖ := by
  have hm : Set.MapsTo g (ball 0 (1/2)) (closedBall (g 0) M) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,h₀]
    exact hb z hz
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hm hu
  rw [h₀,dist_eq_norm,dist_zero_right] at hh
  exact hh.trans_eq (by ring)

def crossTerm (f : ℂ → ℂ → ℂ) (u v : ℂ) := (f u v/f 0 v)/(f u 0/f 0 0)

theorem crossed (hx : ∀ z ∈ inner, DifferentiableOn ℂ (f · z) inner)
    (hy : ∀ z ∈ inner, DifferentiableOn ℂ (f z) inner)
    (hn : ∀ u ∈ inner, ∀ v ∈ inner, f u v ≠ 0)
    (hb : ∀ u ∈ inner, ∀ v ∈ inner, ‖crossTerm f u v - 1‖ ≤ M)
    (hu : u ∈ inner) (hv : v ∈ inner) :
    ‖crossTerm f u v - 1‖ ≤ 4*M*‖u‖*‖v‖ := by
  have he : ∀ t ∈ inner, ‖crossTerm f t v - 1‖ ≤ 2*M*‖v‖ := by
    intro t ht
    apply inside _ _ (hb t ht) hv
    · exact ((hy t ht).div (hy 0 origin) (hn 0 origin)).div_const _
    rw [crossTerm,div_self (div_ne_zero (hn t ht 0 origin) (hn _ origin _ origin))]
  have hg : DifferentiableOn ℂ (crossTerm f · v) inner :=
    ((hx v hv).div_const _).div ((hx 0 origin).div_const _) fun t ht =>
      div_ne_zero (hn t ht _ origin) (hn _ origin _ origin)
  have h₀ : crossTerm f 0 v = 1 := by
    rw [crossTerm,div_self (hn _ origin _ hv),div_self (hn _ origin _ origin),div_one]
  exact (inside hg h₀ he hu).trans_eq (by ring)

theorem log_near {a : ℂ} (ha : a ≠ 0) (ht : ‖a-1‖ ≤ 1/2) :
    |Real.log ‖a‖| ≤ 2*‖a-1‖ := by
  have hp := norm_pos_iff.mpr ha
  have hh := abs_le.mp (abs_norm_sub_norm_le a 1)
  rw [norm_one] at hh
  have hi : ‖a‖⁻¹ ≤ 2*‖a-1‖+1 := by rw [← one_div,div_le_iff₀ hp]; nlinarith
  rw [abs_le]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  constructor <;> linarith [Real.log_le_sub_one_of_pos hp]

theorem log_crossed (hx : ∀ z ∈ inner, DifferentiableOn ℂ (f · z) inner)
    (hy : ∀ z ∈ inner, DifferentiableOn ℂ (f z) inner)
    (hn : ∀ u ∈ inner, ∀ v ∈ inner, f u v ≠ 0)
    (hb : ∀ u ∈ inner, ∀ v ∈ inner, ‖crossTerm f u v - 1‖ ≤ M) (hM : M ≤ 1/2)
    (hu : u ∈ inner) (hv : v ∈ inner) :
    |(Real.log ‖f u v‖ - Real.log ‖f 0 v‖) -
      (Real.log ‖f u 0‖ - Real.log ‖f 0 0‖)| ≤ 8*M*‖u‖*‖v‖ := by
  have ha := div_ne_zero (hn u hu v hv) (hn _ origin v hv)
  have hz := div_ne_zero (hn u hu _ origin) (hn _ origin _ origin)
  have hl := log_near (div_ne_zero ha hz) ((hb u hu v hv).trans hM)
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hz),
    norm_div,norm_div,Real.log_div (norm_ne_zero_iff.mpr (hn u hu v hv))
      (norm_ne_zero_iff.mpr (hn _ origin v hv)),
    Real.log_div (norm_ne_zero_iff.mpr (hn u hu _ origin))
      (norm_ne_zero_iff.mpr (hn _ origin _ origin))] at hl
  refine hl.trans ((mul_le_mul_of_nonneg_left (crossed hx hy hn hb hu hv)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  ring

end Knots

end Exciton
