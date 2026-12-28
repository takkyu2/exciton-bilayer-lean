module

public import Exciton.DeskUnit

/-! A bound on the charge reader for non-real Fourier phases using the Hilbert operator norm. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Coupled
open scoped ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : Mat (Word X)} {n : ℕ} {θ φ : I → ℂ}
    (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))

omit [Fintype I] [DecidableEq I] in
theorem tag_bound (t : ℂ) (i : I) {n : ℝ} (hn : ∀ x, |f i x| ≤ n) :
    ‖numberTag f t i‖ ≤ Real.exp (n*|t.im|) := by
  rw [numberTag,l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr ?_
  intro x
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.I_re,mul_zero,Complex.I_im,mul_one,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_sub]
  exact (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hn x) (abs_nonneg _))

theorem spin_charge (n : ℕ) (p : Pair n) :
    |Coupled.coord p.1 + Coupled.coord p.2| ≤ n := by
  have hi : (p.1.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp p.1.isLt
  have hj : (p.2.val:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp p.2.isLt
  rw [Coupled.coord,Coupled.coord,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.1.val,Nat.cast_nonneg (α:=ℝ) p.2.val]

end Desk

end Exciton
