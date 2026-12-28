module

public import Exciton.CoupledSum
public import Exciton.Entropy

/-! Completing the square in the heat exponent. A real weight on every allowed depth. -/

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

def cost (n : ℕ) (v : ℝ) : Mat (Pair n) :=
  cas n - (2*v) • mag n + (v^2-(n+1)) • (1:Mat (Pair n))

def gas (n : ℕ) (v g : ℝ) := (-g) • cost n v
def energy (n j p : ℕ) (v : ℝ) := ((j:ℝ)-v)^2 + j + 2*v*p - (n+1)

theorem cost_adj (n : ℕ) (v : ℝ) : (cost n v).IsHermitian := by
  simp [IsHermitian,cost,conjTranspose_smul,(cas_adj n).eq,(mag_adj n).eq]

theorem gas_adj (n : ℕ) (v g : ℝ) : (gas n v g).IsHermitian := by
  rw [gas,IsHermitian,conjTranspose_smul,(cost_adj n v).eq,star_trivial]

theorem energy_eq (n j p : ℕ) (v g : ℝ) :
    Complex.exp (((-g:ℝ):ℂ) * ((v^2-(n+1):ℝ):ℂ)) *
       weight j p ((-g:ℝ):ℂ) ((g*(2*v):ℝ):ℂ) =
         (Real.exp (-g * energy n j p v) : ℂ) := by
  rw [weight,← Complex.exp_add,Complex.ofReal_exp,energy]
  congr 1
  push_cast
  ring

theorem gas_trace (n : ℕ) (v g : ℝ) :
    (exp (gas n v g)).trace.re =
      ∑ j ∈ range (n+1), ∑ p ∈ range (2*j+1), Real.exp (-g * energy n j p v) := by
  have he : gas n v g = (((-g:ℝ):ℂ)*((v^2-(n+1):ℝ):ℂ)) • (1:Mat (Pair n)) +
      tilted n ((-g:ℝ):ℂ) ((g*(2*v):ℝ):ℂ) := by
    rw [gas,cost,tilted]
    simp only [← Complex.coe_smul]
    push_cast
    module
  rw [he,Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),Ribbon.exp_scalar,
    Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,spin_sum]
  simp only [Finset.mul_sum,energy_eq,Complex.re_sum,Complex.ofReal_re]

theorem gas_floor (hg : 0 ≤ g) (hv : 0 ≤ v) (hv' : v ≤ n) :
    1 ≤ (exp (gas n v g)).trace.re := by
  let j := ⌊v⌋₊
  have hj : (j:ℝ) ≤ v := Nat.floor_le hv
  have hj' : v < (j:ℝ)+1 := Nat.lt_floor_add_one v
  have h : j ≤ n := by exact_mod_cast hj.trans hv'
  have hm : energy n j 0 v ≤ 0 := by
    simp only [energy,Nat.cast_zero,mul_zero,add_zero]
    nlinarith
  rw [gas_trace]
  apply le_trans _ (single_le_sum (fun i _ => sum_nonneg fun _ _ =>
    (Real.exp_pos _).le) (mem_range.mpr (Nat.lt_succ_of_le h)))
  apply le_trans _ (single_le_sum (fun p _ => (Real.exp_pos _).le)
    (mem_range.mpr (show 0 < 2*j+1 by omega)))
  exact Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hg) hm)

end Coupled

end Exciton
