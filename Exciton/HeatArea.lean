module

public import Exciton.HeatSquare

/-! Scalar integrals paying for one interval in the excited subspace. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

theorem right_area (ha : 0 < a) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp ((t-s)* -a)) ≤ 1/a := by
  have hd (s : ℝ) : HasDerivAt (fun u => Real.exp ((t-u)* -a) / a)
      (Real.exp ((t-s)* -a)) s := by
    have he := ((((hasDerivAt_id' s).const_sub t).mul_const (-a)).exp).div_const a
    convert he using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s => Real.exp ((t-s)* -a)).intervalIntegrable _ _),
    sub_self,zero_mul,Real.exp_zero]
  exact sub_le_self _ (by positivity)

theorem left_area (ha : 0 < a) (t : ℝ) :
    (∫ s in (0:ℝ)..t, Real.exp (s * -a)) ≤ 1/a := by
  have hd (s : ℝ) : HasDerivAt (fun u => -(Real.exp (u* -a) / a))
      (Real.exp (s* -a)) s := by
    have he := ((((hasDerivAt_id' s).mul_const (-a)).exp).div_const a).neg
    convert he using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous fun s => Real.exp (s* -a)).intervalIntegrable _ _),
    zero_mul,Real.exp_zero,sub_neg_eq_add,add_comm]
  exact add_le_of_nonpos_right (by have := Real.exp_pos (t * -a); exact neg_nonpos.mpr (by positivity))

theorem exp_small_inv (ha : 0 < a) : Real.exp (-a) ≤ 1/a := by
  rw [Real.exp_neg,one_div]
  exact (inv_le_inv₀ (Real.exp_pos a) ha).mpr (by linarith [Real.add_one_le_exp a])


end Virtual

end Exciton
