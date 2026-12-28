module

public import Exciton.LocalGenerator

/-! Complex linear response of a cyclic trace with noncommuting layer insertions. -/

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
open Weak
variable {t : ℝ} {U Y Δ F : Fin n → Mat I} {D : Fin (n+1) → Mat I}

theorem ordered_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Fin n → Mat I} (h : ∀ j, Differentiable ℂ fun z => M z j) :
    Differentiable ℂ fun z => Cascade.row (M z) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    simp_rw [Cascade.row]
    exact (h 0).mul (ih (M:=fun z => Fin.tail (M z)) (fun j => h j.succ))

def leaf (U A : Mat I) (τ t : ℝ) (Y : Mat I) : Mat I :=
  U * exp ((-τ) • (A + t • Y))

def book (C : Mat I) (U : Fin n → Mat I) (A : Mat I) (τ t : ℝ) (Y : Fin n → Mat I) : ℂ :=
  (C * Cascade.row (fun j => leaf (U j) A τ t (Y j))).trace

set_option maxHeartbeats 1000000 in
theorem book_diff (C : Mat I) (U : Fin n → Mat I) (A : Mat I) (τ t : ℝ) :
    Differentiable ℂ (book C U A τ t) := by
  have he : Differentiable ℂ (exp : Mat I → Mat I) :=
    fun x => (exp_analytic (𝕂:=ℂ) x).differentiableAt
  have h : Differentiable ℂ fun Y : Fin n → Mat I =>
      Cascade.row (fun j => leaf (U j) A τ t (Y j)) := by
    apply ordered_diff
    intro j
    have hy : Differentiable ℂ fun Y : Fin n → Mat I => (-τ) • (A + t • (Y j)) :=
      ((differentiable_const A).add ((differentiable_apply j).const_smul t)).const_smul (-τ)
    exact (differentiable_const (U j)).mul (he.comp hy)
  exact (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((differentiable_const C).mul h)

def slope (C : Mat I) (U : Fin n → Mat I) (A : Mat I) (τ t : ℝ) (Y : Fin n → Mat I) :=
  fderiv ℂ (book C U A τ t) Y

theorem slope_line (C : Mat I) (U : Fin n → Mat I) (A : Mat I) (τ t : ℝ)
    (Y Δ : Fin n → Mat I) : HasDerivAt (fun z : ℂ => book C U A τ t (Y+z • Δ))
      (slope C U A τ t Y Δ) 0 := by
  have h := ((hasDerivAt_id' (0:ℂ)).smul_const Δ).const_add Y
  simpa [Function.comp_def,slope] using
    (book_diff C U A τ t _).hasFDerivAt.comp_hasDerivAt _ h

def turning (F Y : Fin n → Mat I) (z : ℂ) : Fin n → Mat I := fun j => actBy (z • F j) (Y j)

theorem turning_zero (F Y : Fin n → Mat I) : turning F Y 0 = Y := by
  ext1 j
  simp [turning,actBy]

theorem turning_diff (F Y : Fin n → Mat I) :
    HasDerivAt (turning F Y) (fun j => bracket (F j) (Y j)) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  simpa [turning,actBy,bracket,sub_eq_add_neg] using
    ((hasDerivAt_exp_smul_const (F j) (0:ℂ)).mul_const (Y j)).fun_mul
      (hasDerivAt_exp_smul_const (-F j) 0)


end Ribbon

end Exciton
