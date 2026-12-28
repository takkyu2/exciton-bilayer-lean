module

public import Exciton.CoupledSectors
public import Exciton.TurnEigen

/-! Sector decomposition for a complex field with arbitrary time and fugacity. -/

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

theorem mask_sum (n : ℕ) : ∑ k ∈ range (2*n+1), mask n k = 1 := by
  ext i j
  by_cases h : i=j
  · subst j
    have hh : level i < 2*n+1 := by unfold level; omega
    simp [Matrix.sum_apply,mask,hh]
  simp [Matrix.sum_apply,mask,h]

theorem mask_exp (n k : ℕ) (w : ℂ) :
    mask n k * exp (w • mag n) = Complex.exp (w*((k:ℂ)-n)) • mask n k := by
  have ht : Through (mask n k) ((w*((k:ℂ)-n)) • (1 : Mat (Pair n))) (w • mag n) := by
    rw [Through,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,mask_mag,smul_smul]
  have he := ht.exp
  rw [Through] at he
  rw [Ribbon.exp_scalar,Matrix.smul_mul,Matrix.one_mul] at he
  exact he.symm

def tilted (n : ℕ) (z w : ℂ) := z • cas n + w • mag n

theorem tilted_heat (n k : ℕ) (z w : ℂ) :
    (mask n k * exp (tilted n z w)).trace = Complex.exp (w*((k:ℂ)-n)) * heat n k z := by
  have hc : Commute (w • mag n) (z • cas n) := by
    show _ * _ = _ * _
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,
      (mag_comm n).eq,smul_comm]
  rw [tilted,add_comm (z • cas n),Matrix.exp_add_of_commute _ _ hc,← Matrix.mul_assoc,mask_exp,
    Matrix.smul_mul,trace_smul,smul_eq_mul]
  rfl

theorem joint_heat (n : ℕ) (z w : ℂ) :
    (exp (tilted n z w)).trace =
      ∑ k ∈ range (2*n+1), Complex.exp (w*((k:ℂ)-n)) * heat n k z := by
  simp only [← tilted_heat,← trace_sum,← Matrix.sum_mul,mask_sum,Matrix.one_mul]

end Coupled

end Exciton
