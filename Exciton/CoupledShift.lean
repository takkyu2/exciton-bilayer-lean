module

public import Exciton.CoupledLevel

/-! Adjacent charge-sector identities for the two factorizations of the Casimir. -/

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

theorem step_support {i j : Pair n} (h : stepUp n i j ≠ 0) : level i = level j + 1 := by
  by_contra he
  apply h
  simp only [level] at he
  simp only [stepUp,leftUp,rightUp,Matrix.sub_apply,kroneckerMap_apply,Matrix.one_apply,rise]
  have h₁ : i.2 = j.2 → i.1.val ≠ j.1.val+1 := by
    intro ht hu
    exact he (by rw [ht,hu]; omega)
  have h₂ : i.1 = j.1 → i.2.val ≠ j.2.val+1 := by
    intro ht hu
    exact he (by rw [ht,hu]; omega)
  by_cases a : i.2 = j.2 <;> by_cases b : i.1 = j.1
  · simp [a,b]
  · rw [ite_eq_right (h₁ a),ite_eq_right b]; simp
  · rw [ite_eq_right (h₂ b),ite_eq_right a]; simp
  rw [ite_eq_right a,ite_eq_right b]; simp

theorem step_mask (n k : ℕ) :
    mask n (k+1) * stepUp n = stepUp n * mask n k := by
  ext i j
  rw [mask,mask,diagonal_mul,mul_diagonal]
  by_cases h : stepUp n i j = 0
  · simp [h]
  rw [step_support h]
  simp [mul_ite,ite_mul]

theorem mask_cas (n k : ℕ) :
    mask n k * cas n = mask n k * (stepUp n)ᴴ * stepUp n +
      (((k:ℂ)-n)*((k:ℂ)-n+1)) • mask n k := by
  rw [cas,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mask_mag,Matrix.smul_mul,mask_mag,smul_smul]
  module

theorem mask_cas_next (n k : ℕ) :
    mask n (k+1) * cas n = mask n (k+1) * stepUp n * (stepUp n)ᴴ +
      (((k:ℂ)-n)*((k:ℂ)-n+1)) • mask n (k+1) := by
  rw [cas_back,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    mask_mag,Matrix.smul_mul,mask_mag,smul_smul]
  push_cast
  module

end Coupled

end Exciton
