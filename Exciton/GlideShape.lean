module

public import Exciton.GlideEnvelope

/-! Charge projection hypotheses in dimensionless coordinates. Reality is required only relative to the central value. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

structure Shape (f : ℂ → ℂ) (M δ R : ℝ) : Prop where
  positive : 0 < M
  accuracy : 0 < δ
  small : δ ≤ 1/1000000
  radius : 1 ≤ R
  smooth : Differentiable ℂ f
  estimate : band f M δ
  real : ∀ x : ℝ, |x| ≤ 1/4 → (f x / f 0).im = 0
  tail : ∀ z : ℂ, |z.re| ≤ 1/4 → 1 ≤ |z.im| → |z.im| ≤ Real.pi * R →
    ‖f z‖ ≤ Real.exp (-M/10)

def score (f : ℂ → ℂ) (x : ℝ) := (f x / f 0).re

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem nonzero (hz : ‖z‖ ≤ 2) : f z ≠ 0 := by
  have hp := (Real.exp_pos _).trans_le (hf.estimate z hz).1
  exact fun h => by simp [h] at hp

theorem active : f 0 ≠ 0 := hf.nonzero (by simp)

theorem continuous : Continuous (score f) :=
  Complex.continuous_re.comp ((hf.smooth.continuous.comp Complex.continuous_ofReal).div_const _)

theorem score_zero : score f 0 = 1 := by simp [score,hf.active]

theorem score_real (hx : |x| ≤ 1/4) : (score f x:ℂ) = f x / f 0 :=
  Complex.ext rfl (hf.real x hx).symm

theorem score_positive (hx : |x| ≤ 1/4) : 0 < score f x := by
  by_contra! hh
  have he : Continuous (fun a => score f (a*x)) := hf.continuous.comp (continuous_id.mul_const _)
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' (zero_le_one' ℝ) he.continuousOn
    (show (0:ℝ) ∈ Icc (score f (1*x)) (score f (0*x)) by
      rw [one_mul,zero_mul,hf.score_zero]; exact ⟨hh,zero_le_one⟩)
  have ha' : |a*x| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha.2).trans hx
  have hn : ‖((a*x:ℝ):ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
  apply div_ne_zero (hf.nonzero hn) hf.active
  rw [← hf.score_real ha',show score f (a*x) = 0 from hz,Complex.ofReal_zero]

theorem ratio_norm (hx : |x| ≤ 1/4) :
    ‖f x‖ = score f x * ‖f 0‖ := by
  have hh := congrArg norm (hf.score_real hx)
  rw [Complex.norm_real,Real.norm_of_nonneg (hf.score_positive hx).le,norm_div] at hh
  exact ((eq_div_iff (norm_ne_zero_iff.mpr hf.active)).mp hh).symm

end Shape

end Glide

end Exciton
