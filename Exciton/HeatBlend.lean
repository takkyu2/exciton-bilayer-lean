module

public import Exciton.HeatGrowth

/-! Finite-time Duhamel control for a bounded perturbation of a dissipative operator. -/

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

def blend (A B C : Mat I) (t s : ℝ) := exp (s • A) * B * exp ((t-s) • C)

theorem blend_deriv (A B C : Mat I) (t s : ℝ) :
    HasDerivAt (blend A B C t) (blend A (A*B-B*C) C t s) s := by
  have he := ((hasDerivAt_exp_smul_const A s).mul_const B).fun_mul
    ((hasDerivAt_exp_smul_const' C (t-s)).scomp s ((hasDerivAt_id' s).const_sub t))
  unfold blend
  simpa only [Function.comp_def,neg_smul,one_smul,sub_eq_add_neg,mul_neg,neg_mul,mul_add,
    add_mul,mul_assoc] using! he

theorem blend_integral (A B C : Mat I) (t : ℝ) :
    (∫ s in (0:ℝ)..t, blend A (A*B-B*C) C t s) =
    exp (t • A) * B - B * exp (t • C) := by
  have hc : Continuous (blend A (A*B-B*C) C t) := by unfold blend; fun_prop
  have hd := integral_eq_sub_of_hasDerivAt (fun s _ => blend_deriv A B C t s)
    (hc.intervalIntegrable (0:ℝ) t)
  simpa only [blend,sub_self,sub_zero,zero_smul,exp_zero,one_mul,mul_one] using! hd

theorem blend_bound (A B C : Mat I) (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ s ∈ Set.Icc (0:ℝ) t, ‖blend A (A*B-B*C) C t s‖ ≤ f s) :
    ‖exp (t • A) * B - B * exp (t • C)‖ ≤ ∫ s in (0:ℝ)..t, f s := by
  rw [← blend_integral]
  exact norm_integral_le_of_norm_le ht (Filter.Eventually.of_forall fun s hs =>
    h s (Set.Ioc_subset_Icc_self hs)) (hf.intervalIntegrable ..)

variable [Nonempty I]

theorem Growth.segment (ha : Growth A a) (ht : t ∈ Set.Icc (0:ℝ) 1) (hp : 0 ≤ a) :
    ‖exp (t • A)‖ ≤ Real.exp a :=
  (ha.scale ht.1).exp_le.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left hp ht.2))

theorem growth_lipschitz (ha : Growth A a) (hb : Growth B a) (hp : 0 ≤ a) :
    ‖exp A - exp B‖ ≤ Real.exp a * ‖A-B‖ * Real.exp a := by
  have ht (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      ‖blend A (A*1-1*B) B 1 s‖ ≤ Real.exp a * ‖A-B‖ * Real.exp a := by
    have hh : 1-s ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    rw [blend,Matrix.mul_one,Matrix.one_mul]
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (ha.segment hs hp) (norm_nonneg _)))
      (hb.segment hh hp) (norm_nonneg _) (by positivity))
  simpa only [one_smul,Matrix.mul_one,Matrix.one_mul,integral_const,sub_zero,smul_eq_mul,one_mul]
    using blend_bound A 1 B zero_le_one (f:=fun _ => Real.exp a * ‖A-B‖ * Real.exp a)
      continuous_const ht


end Virtual

end Exciton
