module

public import Exciton.TwinTrace

/-! Analytic control is unchanged up to a constant under independent bounded similarities on the two sides. -/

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
variable {D X Y P R : Mat I} {t r a : ℝ}


theorem pair_nine [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) (hb : (exp (symmPart B)).trace.re ≤ b)
    (hc : ‖C‖ ≤ 9) (hd : ‖D‖ ≤ 9) :
    ‖(exp ((1-dt n) • A) * C * exp (dt n • B) * D).trace‖ ≤ 81*b := by
  have h₀ (X : Mat I) (hx : ‖X‖ ≤ 9) : ‖(1/9:ℝ) • X‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/9)]
    linarith
  have hh := pair_trace he hk ha hb (h₀ C hc) (h₀ D hd)
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/9)] at hh
  linarith

theorem twin_bound [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) (hb : (exp (symmPart B)).trace.re ≤ b)
    (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) (hs : ‖S‖ ≤ 1) (hr : ‖R‖ ≤ 1) :
    ‖(actBy S (exp ((1-dt n) • A)) * C * actBy R (exp (dt n • B)) * D).trace‖ ≤
      81*b := by
  have h₀ (P Q V : Mat I) (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (hv : ‖V‖ ≤ 1) :
      ‖exp (-P)*V*exp Q‖ ≤ 9 := by
    refine (norm_mul_le ..).trans ((mul_le_mul ((norm_mul_le ..).trans
      (mul_le_mul (exp_small (by rwa [norm_neg])) hv (norm_nonneg _) (by norm_num)))
      (exp_small hq) (norm_nonneg _) (by norm_num)).trans ?_)
    norm_num
  have hh := pair_nine he hk ha hb (h₀ S R C hs hr hc) (h₀ R S D hr hs hd)
  simp only [actBy,Matrix.mul_assoc]
  rw [trace_mul_comm (exp S)]
  simpa only [Matrix.mul_assoc] using hh

open Metric

theorem compare_points {f : ℂ → ℂ} (h : Differentiable ℂ f) (hr : 0 < r)
    (hb : ∀ z : ℂ, ‖z‖ ≤ r+r → ‖f z‖ ≤ b) (ht : |t| ≤ r) :
    ‖f t - f 0‖ ≤ b/r * |t| := by
  have hd (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : ‖deriv f z‖ ≤ b/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr h.diffContOnCl
    intro w hw
    apply hb
    simpa using (dist_triangle w z 0).trans (add_le_add (mem_sphere.mp hw).le (mem_closedBall.mp hz))
  have he := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => h z) hd (mem_closedBall_self hr.le) (show (t:ℂ) ∈ closedBall (0:ℂ) r by simpa)
  simpa using he

end Ribbon

end Exciton
