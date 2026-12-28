module

public import Exciton.CoupledBoundary

/-! A two-interval bound from thermal second moments of a matrix and its adjoint. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

theorem twoPart_regular [Nonempty I] (h : H.IsHermitian) (A B : Mat I) :
    Differentiable ℂ (twoPart H A B) ∧
    ∃ M : ℝ, ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖twoPart H A B z‖ ≤ M := by
  let T := (traceLinearMap I ℂ ℂ).toContinuousLinearMap
  constructor
  · have he : Differentiable ℂ (exp : Mat I → Mat I) :=
      fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt
    have hl : Differentiable ℂ (fun z : ℂ => (1-z) • H) := by fun_prop
    have hr : Differentiable ℂ (fun z : ℂ => z • H) := by fun_prop
    exact T.differentiable.comp ((((he.comp hl).mul (differentiable_const A)).mul
      (he.comp hr)).mul (differentiable_const B))
  refine ⟨‖T‖ * ((Real.exp ‖H‖ * ‖A‖) * Real.exp ‖H‖ * ‖B‖),fun z h₀ h₁ => ?_⟩
  apply (T.le_opNorm _).trans
  have he := evol_strip (z:=1-z) h (by simp; linarith) (by simp; linarith)
  gcongr
  apply (norm_mul_le ..).trans
  gcongr
  apply (norm_mul_le ..).trans
  exact mul_le_mul ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
    (evol_strip h h₀ h₁) (norm_nonneg _) (by positivity)

theorem twoPart_le [Nonempty I] (h : H.IsHermitian) (hp : 0 < (exp H).trace.re)
    (ha : rms H A ≤ a) (hc : rms H Aᴴ ≤ a)
    (B : Mat I) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖twoPart H A B t‖ ≤ 6 * ((exp H).trace.re * (‖B‖ * a)) := by
  have hr := twoPart_regular h A B
  have hh := (rms_ge H _).trans ha
  apply strip hr.1 hr.2 (by positivity) _ ht.1 ht.2
  intro z hz
  exact (twoPart_boundary h hp ha hc B hz).trans
    (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg z.im]))

end Coupled

end Exciton
