module

public import Exciton.CoupledClockBound

/-! Entire ordered products of bounded insertions and heat propagators. -/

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

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ}

def row (H : Mat I) (L : ι → Mat I) (x : ι → ℂ) (l : List ι) : Mat I :=
  (l.map fun i => L i * evol H (x i)).prod

def rowPrice (H : Mat I) (L : ι → Mat I) (l : List ι) :=
  (l.map fun i => ‖L i‖ * Real.exp ‖H‖).prod

omit [Fintype ι] in
theorem row_cons (H : Mat I) (L : ι → Mat I) (x : ι → ℂ) (l : List ι) (i : ι) :
    row H L x (i::l) = L i * evol H (x i) * row H L x l := by simp [row]

omit [Fintype ι] in
theorem row_append (H : Mat I) (L : ι → Mat I) (x : ι → ℂ) (l r : List ι) :
    row H L x (l++r) = row H L x l * row H L x r := by simp [row]

omit [Fintype ι] in
theorem row_smooth (H : Mat I) (L : ι → Mat I) (l : List ι) (τ σ y : ι → ℝ) :
    Differentiable ℂ (fun z => row H L (line τ σ y z) l) := by
  induction l with
  | nil => simp [row,differentiable_const]
  | cons i l ih =>
    simp only [row_cons]
    apply Differentiable.mul _ ih
    apply Differentiable.mul (differentiable_const _)
    have he : Differentiable ℂ (exp : Mat I → Mat I) :=
      fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt
    suffices hh : Differentiable ℂ (fun z => line τ σ y z i • H) from he.comp hh
    unfold line
    fun_prop

theorem row_norm [Nonempty I] (h : H.IsHermitian)
    (L : ι → Mat I) (l : List ι) (hτ : Times τ) (hσ : Times σ) (y : ι → ℝ)
    (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) : ‖row H L (line τ σ y z) l‖ ≤ rowPrice H L l := by
  induction l with
  | nil => simp [row,rowPrice]
  | cons i l ih =>
    have hh := hτ.inside hσ y i h₀ h₁
    rw [row_cons]
    simp only [rowPrice,List.map_cons,List.prod_cons]
    apply (norm_mul_le ..).trans
    exact mul_le_mul ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left
      (evol_strip h hh.1 hh.2) (norm_nonneg _))) ih (norm_nonneg _) (by positivity)

theorem row_regular [Nonempty I] (h : H.IsHermitian) (L : ι → Mat I) (l : List ι)
    (w : ℂ) : Regular (fun x => (row H L x l).trace - w) := by
  let T := (traceLinearMap I ℂ ℂ).toContinuousLinearMap
  constructor
  · intro τ σ y
    exact (T.differentiable.comp (row_smooth H L l τ σ y)).sub (differentiable_const _)
  intro τ σ y hτ hσ
  refine ⟨‖T‖*rowPrice H L l+‖w‖,fun z h₀ h₁ => ?_⟩
  exact (norm_sub_le ..).trans (add_le_add_left ((T.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (row_norm h L l hτ hσ y h₀ h₁) (norm_nonneg _))) _)

end Coupled

end Exciton
