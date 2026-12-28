module

public import Exciton.PatchDensity

/-! A time-dependent contraction principle and the exact left-weighted exponential path. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}

open intervalIntegral Filter

theorem evolving [Nonempty I] {F G : ℝ → Mat I}
    (hc : Continuous G) (hd : ∀ t, HasDerivAt F (G t * F t) t)
    (h0 : F 0 = 1) (hg : ∀ t ∈ Set.Icc (0:ℝ) 1, Growth (G t) 0) :
    ‖F 1‖ ≤ 1 := by
  let V (t : ℝ) := (F t)ᴴ * ((G t)ᴴ+G t) * F t
  have hf : Continuous F := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hv : Continuous V := by unfold V; simp only [← star_eq_conjTranspose]; fun_prop
  have he (t : ℝ) : HasDerivAt (fun t => (F t)ᴴ * F t) (V t) t := by
    simpa only [V,Matrix.mul_add,Matrix.add_mul,star_eq_conjTranspose,
      conjTranspose_mul,Matrix.mul_assoc] using! (hd t).star.fun_mul (hd t)
  have ht := integral_eq_sub_of_hasDerivAt (fun t _ => he t)
    (hv.intervalIntegrable (0:ℝ) 1)
  rw [integral_of_le zero_le_one] at ht
  have hn := MeasureTheory.integral_nonpos_of_ae
    (μ:=MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) 1)) (f:=V) (by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t h
      have hp : (G t)ᴴ + G t ≤ 0 := by
        have h' := hg t ⟨h.1.le,h.2⟩
        rw [Growth,zero_smul] at h'
        rw [show (G t)ᴴ + G t = (2:ℝ) • symmPart (G t) from by unfold symmPart; module]
        exact smul_nonpos_of_nonneg_of_nonpos (by norm_num) h'
      have hh := Matrix.nonneg_iff_posSemidef.mp (neg_nonneg.mpr hp)
      have hb := (hh.conjTranspose_mul_mul_same (F t)).nonneg
      rwa [Matrix.mul_neg,Matrix.neg_mul,neg_nonneg] at hb)
  rw [ht,h0,conjTranspose_one,Matrix.one_mul,sub_nonpos] at hn
  have hh := CStarAlgebra.norm_le_norm_of_le_of_nonneg hn
    (posSemidef_conjTranspose_mul_self _).nonneg
  rw [l2_opNorm_conjTranspose_mul_self,norm_one] at hh
  nlinarith

def pushed (A H : Mat I) (u : ℝ) :=
  exp (u • H) * A * exp (-(u • H)) + H

theorem push_deriv (A H : Mat I) (u : ℝ) :
    HasDerivAt (fun t : ℝ => exp (t • H) * exp (t • A))
      (pushed A H u * (exp (u • H) * exp (u • A))) u := by
  have hi : exp (-(u • H)) * exp (u • H) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left,neg_add_cancel,exp_zero]
  rw [pushed,Matrix.add_mul,Matrix.mul_assoc _ (exp (-(u • H))),← Matrix.mul_assoc
    (exp (-(u • H))),hi,Matrix.one_mul,add_comm,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using!
    (hasDerivAt_exp_smul_const' H u).fun_mul (hasDerivAt_exp_smul_const' A u)

end Thermal

end Exciton
