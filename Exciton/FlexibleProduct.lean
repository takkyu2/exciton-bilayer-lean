module

public import Exciton.TracePowers

/-! Finite product limit along moving imaginary-time intervals. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}

variable {ω : Filter ℕ}

def Germ (ω : Filter ℕ) (f : ℕ → Mat I) (A : Mat I) :=
  Tendsto (fun n : ℕ => (n:ℝ) • (f n - 1)) ω (𝓝 A)

variable (hω : ω ≤ atTop)
include hω

theorem Germ.size [Nonempty I] {f : ℕ → Mat I} (h : Germ ω f A) :
    ∀ᶠ n in ω, ‖f n‖ ≤ 1 + (‖A‖ + 1) / (n:ℝ) := by
  unfold Germ at h
  filter_upwards [Eventually.filter_mono hω (eventually_gt_atTop (0:ℕ)),
    h.norm.eventually (gt_mem_nhds (lt_add_one ‖A‖))] with n hn he
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  have hu : ‖f n - 1‖ ≤ (‖A‖+1)/(n:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he.le
  exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one,add_comm]; gcongr)

theorem Germ.limit [Nonempty I] {f : ℕ → Mat I} (h : Germ ω f A) :
    Tendsto (fun n => f n ^ n) ω (𝓝 (exp A)) := by
  let g (s : ℝ) := exp (s • A)
  have hg : HasDerivAt g A 0 := by simpa [g] using hasDerivAt_exp_smul_const A (0:ℝ)
  have h₀ : g 0 = 1 := by simp [g]
  let c := ‖A‖ + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have he : Tendsto (fun n : ℕ => (n:ℝ) * ‖f n-g (dt n)‖ * Real.exp c) ω (𝓝 0) := by
    unfold Germ at h
    have ht := (h.sub ((first_order hg h₀).mono_left hω)).norm.mul_const (Real.exp c)
    simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (Nat.cast_nonneg _),sub_self,norm_zero,zero_mul] using ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [Eventually.filter_mono hω (eventually_gt_atTop (0:ℕ)),Germ.size hω h,
    Eventually.filter_mono hω (step_norm hg h₀)] with n hn hp hq
  have hz : g (dt n)^n = exp A := by
    rw [show g (dt n) = exp (dt n • A) from rfl,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      dt,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_smul]
  change ‖f n^n-exp A‖ ≤ _
  rw [← hz]
  exact (pow_distance (le_add_of_nonneg_right (by positivity)) hp hq n).trans
    (mul_le_mul_of_nonneg_left (Real.one_add_div_pow_le_exp
      (show -(n:ℝ) ≤ c from (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hc)) (by positivity))


end Ribbon

end Exciton
