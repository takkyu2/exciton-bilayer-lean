module

public import Exciton.GlideSelect

/-! Integrated Gaussian comparison on the interval of one period of the projected charge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

def area (M T : ℝ) := ∫ y in -T..T, bell M y

theorem bell_smooth (M : ℝ) : Continuous (bell M) := by unfold bell; fun_prop

theorem area_lower (hM : 0 < M) (hb : 1 ≤ b) :
    Real.exp (-M/64) / 2 ≤ area M b := by
  have h₀ : -(1/4:ℝ) ≤ 1/4 := by norm_num
  have h₁ := intervalIntegral.integral_mono_interval (μ:=volume) (by linarith : -b ≤ -(1/4))
    h₀ (by linarith : (1/4:ℝ) ≤ b) (Eventually.of_forall (fun y => (bell_pos M y).le))
    ((bell_smooth M).intervalIntegrable _ _)
  refine le_trans ?_ h₁
  have he : ∫ _ : ℝ in -(1/4:ℝ)..1/4, Real.exp (-M/64) = Real.exp (-M/64)/2 := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [← he]
  refine intervalIntegral.integral_mono_on h₀ intervalIntegrable_const
    ((bell_smooth M).intervalIntegrable _ _) ?_
  intro y hy
  have hs : y^2 ≤ 1/16 := by nlinarith [hy.1,hy.2]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem area_pos (hM : 0 < M) (hb : 1 ≤ b) : 0 < area M b :=
  lt_of_lt_of_le (by positivity) (area_lower hM hb)

theorem area_wide (M : ℝ) (hb : 1 ≤ b) : area (M/4) b ≤ 2*area M b := by
  have he : bell (M/4) = fun y => bell M (y/2) := by
    funext y
    unfold bell
    congr 1
    ring
  unfold area
  rw [he,intervalIntegral.integral_comp_div _ (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
    (by linarith) (Eventually.of_forall (fun y => (bell_pos M y).le))
    ((bell_smooth M).intervalIntegrable _ _)

theorem area_cost (hM : 0 < M) (hb : 1 ≤ b) (hd : 0 < δ)
    (hn : 128*(1+b) ≤ δ*M) :
    (4*b+1)*Real.exp (-M/12) ≤ δ*area M b := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_lower hM hb) hd.le)
  rw [← div_le_iff₀' (by positivity : 0 < δ)]
  rw [show Real.exp (-M/64) / 2 =
    Real.exp (-M/12) * (Real.exp (M*(13/192)) / 2) by
      rw [← mul_div_assoc,← Real.exp_add]; congr 2; ring,mul_comm (4*b+1),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [div_le_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (M*(13/192))) hd.le]

end Glide

end Exciton
