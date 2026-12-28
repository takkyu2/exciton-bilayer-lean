module

public import Exciton.TracePowers

/-! Reflected half-powers and scalar normalization. -/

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

def shade (k : ℕ) (A : Mat I) := ((A * Aᴴ)^k).trace.re

theorem shade_adj (k : ℕ) (A : Mat I) : shade k Aᴴ = shade k A := by
  rw [shade,shade,conjTranspose_conjTranspose,trace_switch_pow]

theorem shade_left (k : ℕ) (hc : ‖C‖ ≤ 1) (A : Mat I) :
    shade k (C*A) ≤ shade k A := by
  have ht : Cᴴ * C ≤ 1 := by
    have hh : ‖Cᴴ * C‖ ≤ 1 := by
      rw [l2_opNorm_conjTranspose_mul_self]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hc
    have he := Growth.norm hh
    rwa [Growth,one_smul,symm_self (posSemidef_conjTranspose_mul_self _).isHermitian] at he
  have hp := (Matrix.le_iff.mp ht).conjTranspose_mul_mul_same A
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_assoc _ C _,
    ← conjTranspose_mul] at hp
  rw [shade,shade,trace_switch_pow (C*A),trace_switch_pow A]
  exact power_order (posSemidef_conjTranspose_mul_self _).nonneg (Matrix.le_iff.mpr hp) _

theorem shade_right (k : ℕ) (hc : ‖C‖ ≤ 1) (A : Mat I) :
    shade k (A*C) ≤ shade k A := by
  rw [← shade_adj _ (A*C),conjTranspose_mul,← shade_adj _ A]
  exact shade_left _ (by rwa [← star_eq_conjTranspose,norm_star]) _

theorem shade_exp (k : ℕ) (A : Mat I) (b : ℝ) :
    shade k (Real.exp b • A) = Real.exp ((k+k:ℕ)*b) * shade k A := by
  rw [shade,shade,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    smul_pow,trace_smul,Complex.smul_re,smul_eq_mul,Real.exp_nat_mul,pow_add,mul_pow]

end Ribbon

end Exciton
