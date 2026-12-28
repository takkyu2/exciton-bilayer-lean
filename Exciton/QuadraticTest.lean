module

public import Exciton.TwoDirections

/-! Positive quadratic coefficient of a Gram square. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff
variable {f g : ℝ → ℝ} {J : Type} [Fintype J]

def quad (f : ℝ → ℝ) := deriv (deriv f) 0

theorem differential (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

theorem twice (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ContDiff.deriv' (by simpa using hf)

theorem quad_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    quad (fun x => f x + g x) = quad f + quad g := by
  have h : deriv (fun x => f x + g x) = fun x => deriv f x + deriv g x :=
    funext fun x => ((differential hf x).hasDerivAt.fun_add (differential hg x).hasDerivAt).deriv
  unfold quad
  rw [h]
  exact ((differential (twice hf) 0).hasDerivAt.fun_add
    (differential (twice hg) 0).hasDerivAt).deriv

theorem quad_sum {F : J → ℝ → ℝ} (h : ∀ j, ContDiff ℝ ∞ (F j)) :
    quad (fun s => ∑ j, F j s) = ∑ j, quad (F j) := by
  suffices ∀ S : Finset J, quad (fun s => ∑ j ∈ S, F j s) = ∑ j ∈ S, quad (F j) from this _
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp [quad]
  | insert j S hj ih =>
    simp only [sum_insert hj]
    rw [quad_add (h j) (by fun_prop),ih]

theorem quad_scale (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    quad (fun x => c * f x) = c * quad f := by
  have h : deriv (fun x => c * f x) = fun x => c * deriv f x :=
    funext fun x => ((differential hf x).hasDerivAt.const_mul c).deriv
  unfold quad
  rw [h]
  exact ((differential (twice hf) 0).hasDerivAt.const_mul c).deriv

theorem quad_pos (hf : ContDiff ℝ ∞ f) (h : ∀ s, 0 ≤ f s) (he : f 0 = 0) :
    0 ≤ quad f := second_nonneg (hf.of_le (by simp)) (fun s => he.le.trans (h s))

theorem square_zero (hf : ContDiff ℝ ∞ f) (h : f 0 = 0) :
    quad (fun s => f s * f s) = 2 * deriv f 0 ^ 2 := by
  have h₁ : deriv (fun s => f s * f s) =
      fun s => deriv f s * f s + f s * deriv f s :=
    funext fun x => ((differential hf x).hasDerivAt.fun_mul (differential hf x).hasDerivAt).deriv
  have a := (differential hf 0).hasDerivAt
  have b := (differential (twice hf) 0).hasDerivAt
  unfold quad
  rw [h₁,((b.fun_mul a).fun_add (a.fun_mul b)).deriv,h]
  ring

theorem complex_zero {F : ℝ → ℂ} (hf : ContDiff ℝ ∞ F) (h : F 0 = 0)
    (hq : quad (fun s => Complex.normSq (F s)) = 0) : deriv F 0 = 0 := by
  have r : ContDiff ℝ ∞ fun s => (F s).re := Complex.reCLM.contDiff.comp hf
  have i : ContDiff ℝ ∞ fun s => (F s).im := Complex.imCLM.contDiff.comp hf
  have hd := (hf.differentiable (by simp) 0).hasDerivAt
  change quad (fun s => (F s).re * (F s).re + (F s).im * (F s).im) = 0 at hq
  rw [quad_add (r.mul r) (i.mul i),square_zero r (by simp [h]),square_zero i (by simp [h])] at hq
  have hr : deriv (fun s => (F s).re) 0 = (deriv F 0).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  have hi : deriv (fun s => (F s).im) 0 = (deriv F 0).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd).deriv
  rw [hr,hi] at hq
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> nlinarith [sq_nonneg (deriv F 0).re,sq_nonneg (deriv F 0).im]

end Winding

end Exciton
