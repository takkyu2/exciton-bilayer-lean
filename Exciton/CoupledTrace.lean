module

public import Exciton.CoupledShift

/-! Exactly one excess highest weight between adjacent sectors, before evaluating its multiplicity. -/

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

def excess (n k : ℕ) : Mat (Pair n) →ₗ[ℂ] ℂ where
  toFun A := (mask n k * A).trace - (mask n (k+1) * A).trace
  map_add' := by intros; simp only [Matrix.mul_add,trace_add]; abel
  map_smul' := by intros; simp only [RingHom.id_apply,Matrix.mul_smul,trace_smul,smul_sub]

theorem common_part (n k p : ℕ) :
    (mask n k * (stepUp n)ᴴ * stepUp n * cas n ^ p).trace =
    (mask n (k+1) * stepUp n * (stepUp n)ᴴ * cas n ^ p).trace := by
  have ht := (step_comm n).pow_left p
  rw [step_mask,Matrix.mul_assoc _ (stepUp n),(show stepUp n * cas n ^ p = cas n ^ p * stepUp n
    from ht.symm.eq),← Matrix.mul_assoc,trace_mul_comm _ (stepUp n)]
  simp only [Matrix.mul_assoc]

theorem excess_pow (n k p : ℕ) :
    excess n k (cas n ^ p) = (((k:ℂ)-n)*((k:ℂ)-n+1)) ^ p * excess n k 1 := by
  induction p with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ p ih =>
    rw [pow_succ' (cas n),pow_succ',mul_assoc,← ih]
    change (mask n k * (cas n * cas n ^ p)).trace - (mask n (k+1) * (cas n * cas n ^ p)).trace =
      _ * ((mask n k * cas n ^ p).trace - (mask n (k+1) * cas n ^ p).trace)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mask_cas n k,mask_cas_next]
    simp only [Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,common_part n k p]
    ring

theorem excess_exp (n k : ℕ) (z : ℂ) :
    excess n k (exp (z • cas n)) = Complex.exp (z * (((k:ℂ)-n)*((k:ℂ)-n+1))) * excess n k 1 := by
  have h := (expSeries_hasSum_exp (𝕂:=ℂ) (z • cas n)).map (excess n k).toAddMonoidHom
    (excess n k).continuous_of_finiteDimensional
  rw [Complex.exp_eq_exp_ℂ]
  apply h.unique
  apply ((expSeries_hasSum_exp (𝕂:=ℂ) (z * (((k:ℂ)-n)*((k:ℂ)-n+1)))).mul_right
    (excess n k 1)).congr_fun
  intro p
  change excess n k _ = _
  simp only [expSeries_apply_eq,smul_pow,map_smul,excess_pow,mul_pow,smul_eq_mul]
  ring

end Coupled

end Exciton
