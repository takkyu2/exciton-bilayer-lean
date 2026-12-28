module

public import Exciton.Sewing

/-! Two Ward identities. The second identity uses a symmetry of the unsourced word. -/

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

theorem Sewing.gauge (h : Sewing C U A D) (τ t : ℝ) (Y : Fin n → Mat I) :
    slope C U A τ t Y (fun j => bracket (D j.succ) (Y j)) = 0 := by
  have he := (book_diff C U A τ t _).hasFDerivAt.comp_hasDerivAt _
    (turning_diff (across D) Y)
  simp only [Function.comp_def,h.turn,turning_zero] at he
  exact he.unique (hasDerivAt_const ..)

theorem Sewing.stationary (h : Sewing C U A D) (τ t : ℝ)
    (hy : ∀ j : Fin n, Commute (D j.succ) (Y j)) (Δ : Fin n → Mat I) :
    slope C U A τ t Y (fun j => bracket (D j.succ) (Δ j)) = 0 := by
  let L := slope C U A τ t Y
  have hi (z : ℂ) : L (turning (across D) Δ z) = L Δ := by
    have he (w : ℂ) : turning (across D) (Y+w • Δ) z =
        Y + w • turning (across D) Δ z := by
      ext1 j
      simp only [turning,across,Pi.add_apply,Pi.smul_apply]
      rw [show ∀ X A B : Mat I, actBy X (A+B) = actBy X A + actBy X B by
        intros; simp [actBy,Matrix.mul_add,Matrix.add_mul],
        act_scale,act_trivial ((hy j).smul_left z)]
    have hh := slope_line C U A τ t Y (turning (across D) Δ z)
    simp_rw [← he,h.turn] at hh
    exact hh.unique (slope_line C U A τ t Y Δ)
  have hv := L.hasFDerivAt.comp_hasDerivAt _ (turning_diff (across D) Δ)
  simp only [Function.comp_def,hi] at hv
  exact hv.unique (hasDerivAt_const ..)


end Ribbon

end Exciton
