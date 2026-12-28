module

public import Exciton.CoupledAngle

/-! A uniform tilt interval and a bound on the relative thermal variance. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

open Filter Topology
variable {c₀ c₁ d : ℝ}

structure Window (n : ℕ) (v g c₀ c₁ d : ℝ) : Prop where
  width : 1 ≤ (n:ℝ)
  cold : 0 < c₀
  low : c₀ ≤ g*n
  high : g*n ≤ c₁
  floor : 0 < d
  above : d*n ≤ v
  below : 2*v ≤ n

def factor (n : ℕ) (v : ℝ) := 2 / Real.sqrt ((n+1:ℝ)^2-v^2)

theorem log_root (n : ℕ) : Real.log (n+1:ℝ) ≤ 2 * Real.sqrt n := by
  rw [Real.log_le_iff_le_exp (by positivity),two_mul,Real.exp_add]
  have hh := Real.add_one_le_exp (Real.sqrt n)
  have he := Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  nlinarith [Real.sqrt_nonneg (n:ℝ),Real.exp_pos (Real.sqrt n)]

namespace Window
variable (w : Window n v g c₀ c₁ d)
include w

theorem n_pos : 0 < (n:ℝ) := zero_lt_one.trans_le w.width
theorem v_pos : 0 < v := (mul_pos w.floor w.n_pos).trans_le w.above
theorem g_pos : 0 < g := pos_of_mul_pos_left (w.cold.trans_le w.low) w.n_pos.le
theorem c_pos : 0 < c₁ := w.cold.trans_le (w.low.trans w.high)

theorem zone : Zone n v g (factor n v) := by
  have hp := w.v_pos
  have hn := w.n_pos
  have hh := w.below
  have he : 0 < (n+1:ℝ)^2-v^2 := by nlinarith
  have hs := Real.sq_sqrt he.le
  refine ⟨hp,by linarith,w.g_pos,by unfold factor; positivity,?_,?_⟩
  · rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith
  rw [factor,div_pow,hs,div_mul_cancel₀ _ he.ne']
  norm_num

theorem spread_pos : 0 ≤ noise n g := by
  have he : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
  have hg := w.g_pos
  unfold noise
  positivity

theorem spread_bound : noise n g / (n:ℝ)^2 ≤ 4/(c₀*Real.sqrt n)+2/n := by
  have hp := w.n_pos
  have hc := w.cold
  have hg := w.g_pos
  have hs := Real.sq_sqrt hp.le
  rw [noise,add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,div_le_iff₀ hg]
    have he := mul_le_mul_of_nonneg_right (log_root n)
      (show 0 ≤ 2*c₀*Real.sqrt n by positivity)
    nlinarith [mul_le_mul_of_nonneg_right w.low hp.le,congrArg (fun x => c₀*x) hs]
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith [w.width]

end Window

end Coupled

end Exciton
