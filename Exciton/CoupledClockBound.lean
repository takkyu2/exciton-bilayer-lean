module

public import Exciton.CoupledClosed
public import Exciton.CoupledCorners

/-! Bounds in a vertical strip for the individual heat propagators. -/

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

theorem evol_unit (h : H.IsHermitian) (r : ℝ) :
    (evol H (r*Complex.I))ᴴ * evol H (r*Complex.I) = 1 := by
  have he : (evol H (r*Complex.I))ᴴ = evol H (-(r*Complex.I)) := by
    simp [evol,← Matrix.exp_conjTranspose,h.eq]
  rw [he,← evol_add,neg_add_cancel,evol_zero]

theorem evol_strip [Nonempty I] (h : H.IsHermitian)
    (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) : ‖evol H z‖ ≤ Real.exp ‖H‖ := by
  have he := congrArg norm (evol_unit h z.im)
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at he
  have hh : ‖evol H (z.im*Complex.I)‖ = 1 := by nlinarith [norm_nonneg (evol H (z.im*Complex.I))]
  have hp := evol_add H (z.re:ℂ) (z.im*Complex.I)
  rw [Complex.re_add_im] at hp
  rw [hp]
  apply (norm_mul_le ..).trans
  rw [hh,mul_one,evol]
  apply (Virtual.exp_norm _).trans
  rw [Real.exp_le_exp,norm_smul,Complex.norm_real,Real.norm_of_nonneg h₀]
  exact mul_le_of_le_one_left (norm_nonneg _) h₁

theorem Times.inside (h : Times τ) (k : Times σ) (y : ι → ℝ) (i : ι)
    (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) :
    0 ≤ (line τ σ y z i).re ∧ (line τ σ y z i).re ≤ 1 := by
  classical
  rw [split_time]
  simp only [assemble,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,
    Complex.ofReal_im,neg_zero,add_zero,mix]
  constructor
  · nlinarith [h.pos i,k.pos i]
  · nlinarith [h.upper i,k.upper i]

end Coupled

end Exciton
