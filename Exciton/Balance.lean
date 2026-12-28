module

public import Exciton.Bridges
public import Exciton.Center
public import Exciton.Ward

/-! A local commutator bound in the thermal state controls the reverse of an event, without a lower bound on the least Gibbs eigenvalue. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {I : Type} [Fintype I] [DecidableEq I]
    {A X : Mat I} {c p a b : ℝ}

def mean (R X : Mat I) := (R * X).trace.re / R.trace.re

theorem tangent (ha : A.IsHermitian) (hn : 0 < (exp A).trace.re)
    (hx : 0 ≤ mean (exp A) (Xᴴ * (A*X-X*A)) + c * mean (exp A) (Xᴴ*X)) :
    mean (exp A) (Xᴴ*X) ≤ Real.exp c * mean (exp A) (X*Xᴴ) := by
  let S := A + c • (1 : Mat I)
  have hs : S.IsHermitian := ha.add (isHermitian_one.smul (by simp [IsSelfAdjoint]))
  have hd : 0 ≤ two S A (S*X-X*A) Xᴴ 0 := by
    rw [mean,mean,← mul_div_assoc,← add_div,le_div_iff₀ hn,zero_mul] at hx
    simp only [two,bridge,zero_smul,exp_zero,one_mul,sub_zero,one_smul]
    rw [trace_mul_comm _ Xᴴ,← Matrix.mul_assoc,trace_mul_comm _ (exp A)]
    rw [show S*X-X*A = A*X-X*A + c • X by
      rw [show S = A + c • 1 from rfl,Matrix.add_mul,Matrix.smul_mul,one_mul,add_sub_right_comm]]
    simpa only [Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
      Complex.smul_re,smul_eq_mul] using hx
  have hm : two S A X Xᴴ 0 ≤ two S A X Xᴴ 1 := by
    have hf (s) := two_left S A X Xᴴ s
    refine monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ))
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt)
      (fun x hx => ?_) (le_refl (0:ℝ)) zero_le_one zero_le_one
    rw [(hf x).deriv]
    exact hd.trans (two_inc hs ha X (interior_subset hx))
  have he : exp S = Real.exp c • exp A := by
    rw [show S = A + c • 1 from rfl,Matrix.exp_add_of_commute _ _
      ((Commute.one_right _).smul_right _),Orbital.exp_scalar,Matrix.mul_smul,mul_one]
  simp only [two,bridge,sub_self,one_smul,zero_smul,exp_zero,one_mul,mul_one,sub_zero,he,
    Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul] at hm
  rw [trace_mul_comm _ Xᴴ,← Matrix.mul_assoc,trace_mul_comm _ (exp A),Matrix.mul_assoc (exp A)] at hm
  rw [mean,mean,← mul_div_assoc]
  exact div_le_div_of_nonneg_right hm hn.le

theorem balance (ha : A.IsHermitian) (hn : 0 < (exp A).trace.re)
    (hx : Bound X a) (hd : Bound (bracket A X) b)
    (hm : p ≤ mean (exp A) (Xᴴ * X))
    (hc : 0 ≤ c) (hk : a*b ≤ c*p) :
    p / Real.exp c ≤ mean (exp A) (X*Xᴴ) := by
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm]
  apply hm.trans (tangent ha hn ?_)
  have h₁ : |mean (exp A) (Xᴴ * (A*X-X*A))| ≤ a*b := by
    rw [mean,abs_div,abs_of_pos hn,div_le_iff₀ hn]
    exact (Complex.abs_re_le_norm _).trans (symmetric_insertion (hx.adj.mul hd) ha)
  linarith [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left hm hc]

end Spread

end Exciton
